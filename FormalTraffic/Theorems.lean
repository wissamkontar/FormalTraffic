import FormalTraffic

/-!
# Traffic flow theory: theorems

Theorems about the definitions in `FormalTraffic.lean`, in the same section order, with a few
further definitions that the theorems use, such as `Triangular.toFundamentalDiagram`. Most
theorems test a definition: they prove a fact that must hold if the definition means what the
literature means. A definition that passes these tests can still be wrong about traffic.
-/

namespace FormalTraffic

/-! ## 1. Traffic states -/

/-- The mean speed of a traffic state is nonnegative. -/
theorem TrafficState.speed_nonneg (s : TrafficState) : 0 ≤ s.speed :=
  div_nonneg s.flow_nonneg s.density_nonneg

/-- **The fundamental relation `q = k v` holds for every traffic state.** -/
theorem TrafficState.flow_eq_density_mul_speed (s : TrafficState) :
    s.flow = s.density * s.speed := by
  rcases eq_or_ne s.density 0 with h | h
  · simp [h, s.flow_eq_zero_of_density_eq_zero h]
  · rw [TrafficState.speed, mul_div_cancel₀ _ h]

/-- Density and mean spacing are reciprocal: `k s = 1` when `k ≠ 0`. -/
theorem TrafficState.density_mul_spacing (s : TrafficState) (h : s.density ≠ 0) :
    s.density * s.spacing = 1 := by
  rw [TrafficState.spacing, mul_one_div_cancel h]

/-- Flow and mean headway are reciprocal: `q h = 1` when `q ≠ 0`. -/
theorem TrafficState.flow_mul_headway (s : TrafficState) (h : s.flow ≠ 0) :
    s.flow * s.headway = 1 := by
  rw [TrafficState.headway, mul_one_div_cancel h]

/-- Speed is spacing divided by headway: `v = s / h`. At a state with no flow both sides are
`0`. For stopped traffic this value is the limit of `s / h` as the headway grows without bound.
For an empty road it holds only by Lean's division by zero. -/
theorem TrafficState.speed_eq_spacing_div_headway (s : TrafficState) :
    s.speed = s.spacing / s.headway := by
  rw [TrafficState.speed, TrafficState.spacing, TrafficState.headway, one_div, one_div,
    div_inv_eq_mul, div_eq_mul_inv, mul_comm]

/-- Spacing is gap plus vehicle length: `s = g + ℓ`. -/
theorem TrafficState.gap_add_vehicleLength (s : TrafficState) (vehicleLength : ℝ) :
    s.gap vehicleLength + vehicleLength = s.spacing := by
  rw [TrafficState.gap, sub_add_cancel]

/-! ## 2. Conservation of vehicles -/

/-- Uniform traffic in a given state: the cumulative count `N(x, t) = q t − k x`. -/
def TrafficState.uniformCount (s : TrafficState) : CumulativeCount where
  count := fun x t => s.flow * t - s.density * x
  count_monotone_in_time := fun x a b hab => by
    show s.flow * a - s.density * x ≤ s.flow * b - s.density * x
    have := mul_le_mul_of_nonneg_left hab s.flow_nonneg
    linarith
  count_antitone_in_space := fun t a b hab => by
    show s.flow * t - s.density * b ≤ s.flow * t - s.density * a
    have := mul_le_mul_of_nonneg_left hab s.density_nonneg
    linarith

/-- The flow of uniform traffic is the flow of its state. -/
theorem TrafficState.uniformCount_flow (s : TrafficState) (x t : ℝ) :
    s.uniformCount.flow x t = s.flow := by
  have h : HasDerivAt (fun τ => s.flow * τ - s.density * x) (s.flow * 1) t :=
    ((hasDerivAt_id t).const_mul s.flow).sub_const _
  show deriv (fun τ => s.flow * τ - s.density * x) t = s.flow
  rw [h.deriv, mul_one]

/-- The density of uniform traffic is the density of its state. -/
theorem TrafficState.uniformCount_density (s : TrafficState) (x t : ℝ) :
    s.uniformCount.density x t = s.density := by
  have h : HasDerivAt (fun ξ => s.flow * t - s.density * ξ) (-(s.density * 1)) x :=
    ((hasDerivAt_id x).const_mul s.density).const_sub _
  show -deriv (fun ξ => s.flow * t - s.density * ξ) x = s.density
  rw [h.deriv, mul_one, neg_neg]

/-- Uniform traffic conserves vehicles. The density and the flow are constant here, so both
derivatives are `0`, and the theorem does not test the sign in the equation. -/
theorem TrafficState.uniformCount_conservesVehicles (s : TrafficState) :
    ConservesVehicles s.uniformCount.density s.uniformCount.flow := by
  intro x t
  have hk : (fun τ => s.uniformCount.density x τ) = fun _ => s.density :=
    funext fun τ => s.uniformCount_density x τ
  have hq : (fun ξ => s.uniformCount.flow ξ t) = fun _ => s.flow :=
    funext fun ξ => s.uniformCount_flow ξ t
  rw [hk, hq]
  exact ⟨differentiableAt_const _, differentiableAt_const _, by simp⟩

/-- **The flow and the density of a smooth cumulative count conserve vehicles.** If the count
`N(x, t)` has continuous second derivatives, its flow `q = ∂N/∂t` and its density `k = −∂N/∂x`
satisfy `∂k/∂t + ∂q/∂x = 0`, because the mixed second derivatives of `N` are equal. A count with a
shock is not smooth there, and the theorem does not cover it. -/
theorem CumulativeCount.conservesVehicles_of_contDiff (N : CumulativeCount)
    (hN : ContDiff ℝ 2 fun p : ℝ × ℝ => N.count p.1 p.2) :
    ConservesVehicles N.density N.flow := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ × ℝ → ℝ, f = fun p => N.count p.1 p.2 := ⟨_, rfl⟩
  rw [← hf] at hN
  have hd : Differentiable ℝ f := hN.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ f) :=
    (hN.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have ht (x t : ℝ) : HasDerivAt (fun τ : ℝ => ((x, τ) : ℝ × ℝ)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hx (x t : ℝ) : HasDerivAt (fun ξ : ℝ => ((ξ, t) : ℝ × ℝ)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  have hflow : ∀ x t, N.flow x t = fderiv ℝ f (x, t) (0, 1) := by
    intro x t
    have h : HasDerivAt (fun τ => f (x, τ)) (fderiv ℝ f (x, t) (0, 1)) t :=
      (hd (x, t)).hasFDerivAt.comp_hasDerivAt t (ht x t)
    rw [hf] at h ⊢
    exact h.deriv
  have hdens : ∀ x t, N.density x t = -fderiv ℝ f (x, t) (1, 0) := by
    intro x t
    have h : HasDerivAt (fun ξ => f (ξ, t)) (fderiv ℝ f (x, t) (1, 0)) x :=
      (hd (x, t)).hasFDerivAt.comp_hasDerivAt x (hx x t)
    rw [hf] at h ⊢
    exact congrArg Neg.neg h.deriv
  have hg (v p : ℝ × ℝ) : HasFDerivAt (fun p => fderiv ℝ f p v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p (hd2 p).hasFDerivAt
  intro x t
  have e1 : HasDerivAt (fun τ => N.density x τ)
      (-(fderiv ℝ (fderiv ℝ f) (x, t) (0, 1)) (1, 0)) t := by
    have h := ((hg (1, 0) (x, t)).comp_hasDerivAt t (ht x t)).neg
    rw [show (fun τ => N.density x τ) = fun τ => -fderiv ℝ f (x, τ) (1, 0) from
      funext fun τ => hdens x τ]
    exact h
  have e2 : HasDerivAt (fun ξ => N.flow ξ t) ((fderiv ℝ (fderiv ℝ f) (x, t) (1, 0)) (0, 1)) x := by
    have h := (hg (0, 1) (x, t)).comp_hasDerivAt x (hx x t)
    rw [show (fun ξ => N.flow ξ t) = fun ξ => fderiv ℝ f (ξ, t) (0, 1) from
      funext fun ξ => hflow ξ t]
    exact h
  have hs : IsSymmSndFDerivAt ℝ f (x, t) := hN.contDiffAt.isSymmSndFDerivAt (by simp)
  refine ⟨e1.differentiableAt, e2.differentiableAt, ?_⟩
  rw [e1.deriv, e2.deriv, hs.eq (0, 1) (1, 0)]
  ring

/-- The interface speed does not depend on which state is called upstream. -/
theorem shockSpeed_comm (a b : TrafficState) : shockSpeed a b = shockSpeed b a := by
  rw [shockSpeed, shockSpeed, ← neg_sub b.flow, ← neg_sub b.density, neg_div_neg_eq]

/-- **The shock speed is the speed that conserves vehicles across the interface** (the
Rankine–Hugoniot condition). An observer who moves at speed `u` through a stream of flow `q` and
density `k` is passed by `q − k u` vehicles per unit time. For two states of different density,
the same number of vehicles pass the observer on both sides exactly when `u` is the shock
speed, so no vehicle is gained or lost at the interface. -/
theorem shockSpeed_eq_iff (a b : TrafficState) (hne : a.density ≠ b.density) (u : ℝ) :
    a.flow - a.density * u = b.flow - b.density * u ↔ u = shockSpeed a b := by
  have h : b.density - a.density ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [shockSpeed, eq_div_iff h]
  constructor <;> intro h' <;> linarith

/-- **The interface between two uniform states moves at the shock speed.** For a lighter state
`a` and a denser state `b`, the count of `a` is at most the count of `b` exactly at and upstream
of the path `x = u t`, where `u` is `shockSpeed a b`. So the lower envelope of the two counts
shows state `a` upstream of that path and state `b` downstream of it. -/
theorem TrafficState.uniformCount_le_iff (a b : TrafficState) (hlt : a.density < b.density)
    (x t : ℝ) :
    a.uniformCount.count x t ≤ b.uniformCount.count x t ↔ x ≤ shockSpeed a b * t := by
  have hpos : 0 < b.density - a.density := sub_pos.mpr hlt
  show a.flow * t - a.density * x ≤ b.flow * t - b.density * x
    ↔ x ≤ (b.flow - a.flow) / (b.density - a.density) * t
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-! ## 3. Measurement -/

/-- The speed of the state measured over a region is Edie's speed: `q / k = d / t`, with `d` the
total distance traveled and `t` the total time spent in the region. -/
theorem TimeSpaceRegion.state_speed (R : TimeSpaceRegion) : R.state.speed = R.speed := by
  have hA : R.area ≠ 0 := R.area_pos.ne'
  show R.flow / R.density = R.speed
  rcases eq_or_ne R.timeSpent 0 with ht | ht
  · simp [TimeSpaceRegion.flow, TimeSpaceRegion.density, TimeSpaceRegion.speed, ht]
  · simp only [TimeSpaceRegion.flow, TimeSpaceRegion.density, TimeSpaceRegion.speed]
    field_simp

/-- Edie's definitions satisfy the fundamental relation: `q = k v`. -/
theorem TimeSpaceRegion.flow_eq_density_mul_speed (R : TimeSpaceRegion) :
    R.flow = R.density * R.speed := by
  have h := R.state.flow_eq_density_mul_speed
  rw [R.state_speed] at h
  exact h

/-- **The space-mean speed never exceeds the time-mean speed.** The harmonic mean of
positive speeds is at most their arithmetic mean.

Source: J. G. Wardrop, "Some theoretical aspects of road traffic research". -/
theorem spaceMeanSpeed_le_timeMeanSpeed {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) :
    spaceMeanSpeed v ≤ timeMeanSpeed v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [spaceMeanSpeed, timeMeanSpeed]
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum : 0 < ∑ i, 1 / v i :=
      Finset.sum_pos (fun i _ => one_div_pos.mpr (hv i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Fin n))
      (r := fun _ => (1 : ℝ)) (f := v) (g := fun i => 1 / v i)
      (fun i _ => (hv i).le) (fun i _ => (one_div_pos.mpr (hv i)).le)
      (fun i _ => by rw [one_pow, mul_one_div_cancel (hv i).ne'])
    rw [spaceMeanSpeed, timeMeanSpeed, div_le_div_iff₀ hsum hn']
    simpa [sq] using h

/-- **Edie's speed over a short section is the space-mean speed.** If `n` vehicles each cross a
section of length `L` at the speeds `v i`, the distance traveled in the region is `n L` and the
time spent in it is the sum of the crossing times `L / v i`. Edie's speed is then the harmonic
mean of the speeds. The result has its meaning for positive speeds: a vehicle with speed `0`
never crosses the section, and `L / 0` is not a crossing time. -/
theorem TimeSpaceRegion.speed_eq_spaceMeanSpeed (R : TimeSpaceRegion) {n : ℕ} (v : Fin n → ℝ)
    (L : ℝ) (hL : 0 < L) (hd : R.distanceTravelled = n * L)
    (ht : R.timeSpent = ∑ i, L / v i) : R.speed = spaceMeanSpeed v := by
  have e : ∑ i, L / v i = (∑ i, 1 / v i) * L := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [one_div_mul_eq_div]
  rw [TimeSpaceRegion.speed, hd, ht, e, spaceMeanSpeed, mul_div_mul_right _ _ hL.ne']

/-! ## 4. The fundamental diagram -/

/-- The flows of a diagram at the densities from `0` to `k_j` are bounded above. -/
theorem FundamentalDiagram.bddAbove_flows (F : FundamentalDiagram) :
    BddAbove (F.flow '' Set.Icc 0 F.jamDensity) := by
  obtain ⟨M, hM⟩ := F.flow_bounded
  exact ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM x hx.1 hx.2⟩

/-- No equilibrium flow exceeds the capacity: `Q(k) ≤ q_max` at every density from `0` to `k_j`. -/
theorem FundamentalDiagram.flow_le_capacity (F : FundamentalDiagram) (k : ℝ)
    (h0 : 0 ≤ k) (h1 : k ≤ F.jamDensity) : F.flow k ≤ F.capacity :=
  le_csSup F.bddAbove_flows ⟨k, ⟨h0, h1⟩, rfl⟩

/-- The capacity is the lowest ceiling: any flow level `M` that is never exceeded is at least
the capacity. -/
theorem FundamentalDiagram.capacity_le (F : FundamentalDiagram) (M : ℝ)
    (hM : ∀ k, 0 ≤ k → k ≤ F.jamDensity → F.flow k ≤ M) : F.capacity ≤ M := by
  apply csSup_le
  · exact ⟨F.flow 0, 0, ⟨le_rfl, F.jamDensity_pos.le⟩, rfl⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact hM k hk.1 hk.2

/-- The capacity is nonnegative. -/
theorem FundamentalDiagram.capacity_nonneg (F : FundamentalDiagram) : 0 ≤ F.capacity := by
  have h := F.flow_le_capacity 0 le_rfl F.jamDensity_pos.le
  rw [F.flow_zero] at h
  exact h

/-- On the diagram, flow is density times the equilibrium speed: `Q(k) = k V(k)`. -/
theorem FundamentalDiagram.flow_eq_density_mul_speed (F : FundamentalDiagram) (k : ℝ) :
    F.flow k = k * F.speed k := by
  rcases eq_or_ne k 0 with rfl | h
  · simp [F.flow_zero]
  · rw [FundamentalDiagram.speed, mul_div_cancel₀ _ h]

/-- A continuous diagram reaches its capacity: it has a critical density. -/
theorem FundamentalDiagram.IsContinuous.exists_isCriticalDensity {F : FundamentalDiagram}
    (h : F.IsContinuous) : ∃ k, F.IsCriticalDensity k := by
  obtain ⟨k, hk, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr F.jamDensity_pos.le) h
  refine ⟨k, hk.1, hk.2, le_antisymm (F.flow_le_capacity k hk.1 hk.2) ?_⟩
  exact F.capacity_le _ fun x h0 h1 => isMaxOn_iff.mp hmax x ⟨h0, h1⟩

/-- **A diagram with a capacity drop need not reach its capacity.** There is a fundamental
diagram with no critical density. The proof gives one: its free-flow branch `Q(k) = k` rises
toward the flow `1` as `k` approaches `1` without reaching it, and from `k = 1` on the flow
follows a lower congested branch that starts at `1 / 2`. Its capacity is still defined, as the
least upper bound `1`. On such a diagram no density is in free flow or congested in the sense of
`IsFreeFlow` and `IsCongested`. -/
theorem FundamentalDiagram.exists_forall_not_isCriticalDensity :
    ∃ F : FundamentalDiagram, ∀ k, ¬ F.IsCriticalDensity k := by
  let F : FundamentalDiagram :=
    { flow := fun k => if k < 1 then k else (2 - k) / 2
      jamDensity := 2
      jamDensity_pos := by norm_num
      flow_nonneg := fun k h0 h1 => by
        show 0 ≤ if k < 1 then k else (2 - k) / 2
        split_ifs <;> linarith
      flow_zero := by norm_num
      flow_jamDensity := by norm_num
      flow_bounded := ⟨1, fun k h0 h1 => by
        show (if k < 1 then k else (2 - k) / 2) ≤ 1
        split_ifs <;> linarith⟩ }
  have hcap : F.capacity = 1 := by
    apply le_antisymm
    · apply F.capacity_le
      intro k h0 h1
      show (if k < 1 then k else (2 - k) / 2) ≤ 1
      split_ifs <;> linarith
    · apply le_of_forall_lt_imp_le_of_dense
      intro x hx
      rcases le_or_gt 0 x with h0 | h0
      · have h := F.flow_le_capacity x h0 (by show x ≤ 2; linarith)
        have e : F.flow x = x := by
          show (if x < 1 then x else (2 - x) / 2) = x
          simp [hx]
        rwa [e] at h
      · exact h0.le.trans F.capacity_nonneg
  refine ⟨F, fun k hk => ?_⟩
  obtain ⟨h0, _, hk⟩ := hk
  rw [hcap] at hk
  have hk' : (if k < 1 then k else (2 - k) / 2) = 1 := hk
  split_ifs at hk' with h <;> linarith

/-- A section at jam density can send its full capacity: `D(k_j) = q_max`. On a diagram with a
capacity drop, `q_max` overstates the rate at which a queue discharges; see
`FundamentalDiagram.demand`. -/
theorem FundamentalDiagram.demand_jamDensity (F : FundamentalDiagram) :
    F.demand F.jamDensity = F.capacity :=
  rfl

/-- An empty section can receive the full capacity: `S(0) = q_max`. -/
theorem FundamentalDiagram.supply_zero (F : FundamentalDiagram) : F.supply 0 = F.capacity :=
  rfl

/-- At densities from `0` to `k_j`, demand never exceeds capacity. -/
theorem FundamentalDiagram.demand_le_capacity (F : FundamentalDiagram) (k : ℝ)
    (h0 : 0 ≤ k) (h1 : k ≤ F.jamDensity) : F.demand k ≤ F.capacity :=
  csSup_le_csSup F.bddAbove_flows ⟨F.flow 0, 0, ⟨le_rfl, h0⟩, rfl⟩
    (Set.image_mono (Set.Icc_subset_Icc_right h1))

/-- At densities from `0` to `k_j`, supply never exceeds capacity. -/
theorem FundamentalDiagram.supply_le_capacity (F : FundamentalDiagram) (k : ℝ)
    (h0 : 0 ≤ k) (h1 : k ≤ F.jamDensity) : F.supply k ≤ F.capacity :=
  csSup_le_csSup F.bddAbove_flows ⟨F.flow k, k, ⟨le_rfl, h1⟩, rfl⟩
    (Set.image_mono (Set.Icc_subset_Icc_left h0))

/-- At densities from `0` to `k_j`, the equilibrium flow is at most the demand: `Q(k) ≤ D(k)`. -/
theorem FundamentalDiagram.flow_le_demand (F : FundamentalDiagram) (k : ℝ)
    (h0 : 0 ≤ k) (h1 : k ≤ F.jamDensity) : F.flow k ≤ F.demand k :=
  le_csSup (F.bddAbove_flows.mono (Set.image_mono (Set.Icc_subset_Icc_right h1)))
    ⟨k, ⟨h0, le_rfl⟩, rfl⟩

/-- At densities from `0` to `k_j`, the equilibrium flow is at most the supply: `Q(k) ≤ S(k)`. -/
theorem FundamentalDiagram.flow_le_supply (F : FundamentalDiagram) (k : ℝ)
    (h0 : 0 ≤ k) (h1 : k ≤ F.jamDensity) : F.flow k ≤ F.supply k :=
  le_csSup (F.bddAbove_flows.mono (Set.image_mono (Set.Icc_subset_Icc_left h0)))
    ⟨k, ⟨le_rfl, h1⟩, rfl⟩

/-- At densities from `0` to `k_j`, demand is never negative. -/
theorem FundamentalDiagram.demand_nonneg (F : FundamentalDiagram) (k : ℝ)
    (h0 : 0 ≤ k) (h1 : k ≤ F.jamDensity) : 0 ≤ F.demand k :=
  (F.flow_nonneg k h0 h1).trans (F.flow_le_demand k h0 h1)

/-- At densities from `0` to `k_j`, supply is never negative. -/
theorem FundamentalDiagram.supply_nonneg (F : FundamentalDiagram) (k : ℝ)
    (h0 : 0 ≤ k) (h1 : k ≤ F.jamDensity) : 0 ≤ F.supply k :=
  (F.flow_nonneg k h0 h1).trans (F.flow_le_supply k h0 h1)

/-- Traffic that obeys a diagram never carries more than its capacity. -/
theorem TrafficState.IsEquilibrium.flow_le_capacity {s : TrafficState} {F : FundamentalDiagram}
    (h : s.IsEquilibrium F) : s.flow ≤ F.capacity := by
  rw [h.2]
  exact F.flow_le_capacity _ s.density_nonneg h.1

/-- Traffic that obeys a diagram travels at its equilibrium speed: `v = V(k)`. -/
theorem TrafficState.IsEquilibrium.speed_eq {s : TrafficState} {F : FundamentalDiagram}
    (h : s.IsEquilibrium F) : s.speed = F.speed s.density := by
  rw [TrafficState.speed, h.2, FundamentalDiagram.speed]

/-! ## 5. Specific fundamental diagrams -/

/-! ### Greenshields -/

/-- Greenshields' speed is nonnegative up to the jam density. -/
theorem Greenshields.speed_nonneg (G : Greenshields) (k : ℝ) (h1 : k ≤ G.jamDensity) :
    0 ≤ G.speed k :=
  mul_nonneg G.freeFlowSpeed_pos.le (sub_nonneg.mpr ((div_le_one G.jamDensity_pos).mpr h1))

/-- The shortfall below capacity is a square: `q_max − Q(k) = (v_f / k_j) (k − k_j / 2)²`. -/
theorem Greenshields.capacity_sub_flow (G : Greenshields) (k : ℝ) :
    G.capacity - G.flow k = G.freeFlowSpeed / G.jamDensity * (k - G.jamDensity / 2) ^ 2 := by
  have hκ : G.jamDensity ≠ 0 := G.jamDensity_pos.ne'
  simp only [Greenshields.capacity, Greenshields.flow, Greenshields.speed]
  field_simp
  ring

/-- Greenshields' flow never exceeds `v_f k_j / 4`. -/
theorem Greenshields.flow_le_capacity (G : Greenshields) (k : ℝ) : G.flow k ≤ G.capacity := by
  have hu := G.freeFlowSpeed_pos
  have hκ := G.jamDensity_pos
  have h : 0 ≤ G.freeFlowSpeed / G.jamDensity * (k - G.jamDensity / 2) ^ 2 := by positivity
  linarith [G.capacity_sub_flow k]

/-- Greenshields' flow at half the jam density is `v_f k_j / 4`. -/
theorem Greenshields.flow_criticalDensity (G : Greenshields) :
    G.flow G.criticalDensity = G.capacity := by
  have h := G.capacity_sub_flow G.criticalDensity
  rw [Greenshields.criticalDensity] at h ⊢
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h
  linarith

/-- **The parabola of Greenshields' model is a fundamental diagram.** -/
noncomputable def Greenshields.toFundamentalDiagram (G : Greenshields) : FundamentalDiagram where
  flow := G.flow
  jamDensity := G.jamDensity
  jamDensity_pos := G.jamDensity_pos
  flow_nonneg := fun k h0 h1 => mul_nonneg h0 (G.speed_nonneg k h1)
  flow_zero := by simp [Greenshields.flow]
  flow_jamDensity := by simp [Greenshields.flow, Greenshields.speed, G.jamDensity_pos.ne']
  flow_bounded := ⟨G.capacity, fun k _ _ => G.flow_le_capacity k⟩

/-- Half the jam density lies between `0` and `k_j`. -/
theorem Greenshields.criticalDensity_mem (G : Greenshields) :
    0 ≤ G.criticalDensity ∧ G.criticalDensity ≤ G.jamDensity := by
  have h := G.jamDensity_pos
  rw [Greenshields.criticalDensity]
  constructor <;> linarith

/-- **The capacity of Greenshields' diagram is `v_f k_j / 4`**: the capacity derived from the
curve equals the textbook formula. -/
theorem Greenshields.toFundamentalDiagram_capacity (G : Greenshields) :
    G.toFundamentalDiagram.capacity = G.capacity := by
  apply le_antisymm
  · exact G.toFundamentalDiagram.capacity_le _ fun k _ _ => G.flow_le_capacity k
  · have h := G.toFundamentalDiagram.flow_le_capacity G.criticalDensity
      G.criticalDensity_mem.1 G.criticalDensity_mem.2
    rwa [show G.toFundamentalDiagram.flow G.criticalDensity = G.capacity from
      G.flow_criticalDensity] at h

/-- Half the jam density is a critical density of Greenshields' diagram. -/
theorem Greenshields.isCriticalDensity (G : Greenshields) :
    G.toFundamentalDiagram.IsCriticalDensity G.criticalDensity :=
  ⟨G.criticalDensity_mem.1, G.criticalDensity_mem.2, by
    rw [G.toFundamentalDiagram_capacity]; exact G.flow_criticalDensity⟩

/-- The equilibrium speed of Greenshields' diagram is his straight line, at every density other
than zero. At `k = 0` the line gives `v_f`, and the equilibrium speed of the diagram is `0` by
Lean's division by zero. -/
theorem Greenshields.toFundamentalDiagram_speed (G : Greenshields) (k : ℝ) (hk : k ≠ 0) :
    G.toFundamentalDiagram.speed k = G.speed k := by
  rw [FundamentalDiagram.speed, show G.toFundamentalDiagram.flow k = k * G.speed k from rfl,
    mul_div_cancel_left₀ _ hk]

/-- Greenshields' diagram is continuous. -/
theorem Greenshields.isContinuous (G : Greenshields) : G.toFundamentalDiagram.IsContinuous := by
  have h : Continuous fun k => k * (G.freeFlowSpeed * (1 - k / G.jamDensity)) := by fun_prop
  exact h.continuousOn

/-- Greenshields' diagram is concave. The proof shows that the chord between two densities `x` and
`y` lies below the parabola by `(v_f / k_j) a b (x − y)²` at the density `a x + b y` (`a, b ≥ 0`,
`a + b = 1`). -/
theorem Greenshields.isConcave (G : Greenshields) : G.toFundamentalDiagram.IsConcave := by
  refine ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab => ?_⟩
  have hκ : G.jamDensity ≠ 0 := G.jamDensity_pos.ne'
  have key : G.flow (a * x + b * y) - (a * G.flow x + b * G.flow y)
      = G.freeFlowSpeed / G.jamDensity * (a * b * (x - y) ^ 2) := by
    obtain rfl : b = 1 - a := by linarith
    simp only [Greenshields.flow, Greenshields.speed]
    field_simp
    ring
  have hnn : 0 ≤ G.freeFlowSpeed / G.jamDensity * (a * b * (x - y) ^ 2) :=
    mul_nonneg (div_nonneg G.freeFlowSpeed_pos.le G.jamDensity_pos.le)
      (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
  show a • G.flow x + b • G.flow y ≤ G.flow (a • x + b • y)
  simp only [smul_eq_mul]
  linarith

/-- The slope of the parabola of Greenshields' model at density `k` is `v_f (1 − 2 k / k_j)`. -/
theorem Greenshields.hasDerivAt_flow (G : Greenshields) (k : ℝ) :
    HasDerivAt G.flow (G.freeFlowSpeed * (1 - 2 * k / G.jamDensity)) k := by
  have hκ : G.jamDensity ≠ 0 := G.jamDensity_pos.ne'
  have h := (hasDerivAt_id' k).mul
    ((((hasDerivAt_id' k).div_const G.jamDensity).const_sub 1).const_mul G.freeFlowSpeed)
  show HasDerivAt (fun k => k * (G.freeFlowSpeed * (1 - k / G.jamDensity))) _ k
  convert h using 1
  field_simp
  ring

/-- **The kinematic wave speed of Greenshields' diagram is `v_f (1 − 2 k / k_j)`**: forward below
half the jam density, backward above it. -/
theorem Greenshields.toFundamentalDiagram_waveSpeed (G : Greenshields) (k : ℝ) :
    G.toFundamentalDiagram.waveSpeed k = G.freeFlowSpeed * (1 - 2 * k / G.jamDensity) :=
  (G.hasDerivAt_flow k).deriv

/-- The free-flow speed derived from Greenshields' curve is the parameter `v_f`. -/
theorem Greenshields.toFundamentalDiagram_freeFlowSpeed (G : Greenshields) :
    G.toFundamentalDiagram.freeFlowSpeed = G.freeFlowSpeed := by
  have h := (G.hasDerivAt_flow 0).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici)
  rw [mul_zero, zero_div, sub_zero, mul_one] at h
  exact h

/-! ### Triangular -/

/-- The sum `v_f + w` is positive. -/
theorem Triangular.freeFlowSpeed_add_waveSpeed_pos (T : Triangular) :
    0 < T.freeFlowSpeed + T.waveSpeed :=
  add_pos T.freeFlowSpeed_pos T.waveSpeed_pos

/-- The critical density is positive. -/
theorem Triangular.criticalDensity_pos (T : Triangular) : 0 < T.criticalDensity :=
  div_pos (mul_pos T.waveSpeed_pos T.jamDensity_pos) T.freeFlowSpeed_add_waveSpeed_pos

/-- The critical density is below the jam density. -/
theorem Triangular.criticalDensity_lt_jamDensity (T : Triangular) :
    T.criticalDensity < T.jamDensity := by
  rw [Triangular.criticalDensity, div_lt_iff₀ T.freeFlowSpeed_add_waveSpeed_pos]
  nlinarith [mul_pos T.freeFlowSpeed_pos T.jamDensity_pos]

/-- The capacity in terms of the three parameters: `q_max = v_f w k_j / (v_f + w)`. -/
theorem Triangular.capacity_eq (T : Triangular) :
    T.capacity =
      T.freeFlowSpeed * T.waveSpeed * T.jamDensity / (T.freeFlowSpeed + T.waveSpeed) := by
  rw [Triangular.capacity, Triangular.criticalDensity]
  ring

/-- At the critical density the congested branch meets the free-flow branch. -/
theorem Triangular.congestedBranch_criticalDensity (T : Triangular) :
    T.waveSpeed * (T.jamDensity - T.criticalDensity) = T.capacity := by
  have h : T.freeFlowSpeed + T.waveSpeed ≠ 0 := T.freeFlowSpeed_add_waveSpeed_pos.ne'
  rw [Triangular.capacity, Triangular.criticalDensity]
  field_simp
  ring

/-- Up to the critical density the flow follows the free-flow branch: `Q(k) = v_f k`. -/
theorem Triangular.flow_of_le_criticalDensity (T : Triangular) (k : ℝ)
    (hk : k ≤ T.criticalDensity) : T.flow k = T.freeFlowSpeed * k := by
  apply min_eq_left
  calc T.freeFlowSpeed * k
      ≤ T.capacity := mul_le_mul_of_nonneg_left hk T.freeFlowSpeed_pos.le
    _ = T.waveSpeed * (T.jamDensity - T.criticalDensity) :=
        T.congestedBranch_criticalDensity.symm
    _ ≤ T.waveSpeed * (T.jamDensity - k) :=
        mul_le_mul_of_nonneg_left (by linarith) T.waveSpeed_pos.le

/-- From the critical density on, the flow follows the congested branch: `Q(k) = w (k_j − k)`. -/
theorem Triangular.flow_of_criticalDensity_le (T : Triangular) (k : ℝ)
    (hk : T.criticalDensity ≤ k) : T.flow k = T.waveSpeed * (T.jamDensity - k) := by
  apply min_eq_right
  calc T.waveSpeed * (T.jamDensity - k)
      ≤ T.waveSpeed * (T.jamDensity - T.criticalDensity) :=
        mul_le_mul_of_nonneg_left (by linarith) T.waveSpeed_pos.le
    _ = T.freeFlowSpeed * T.criticalDensity := T.congestedBranch_criticalDensity
    _ ≤ T.freeFlowSpeed * k := mul_le_mul_of_nonneg_left hk T.freeFlowSpeed_pos.le

/-- The triangular flow at the critical density is the capacity. -/
theorem Triangular.flow_criticalDensity (T : Triangular) :
    T.flow T.criticalDensity = T.capacity :=
  T.flow_of_le_criticalDensity _ le_rfl

/-- The triangular flow never exceeds the capacity. -/
theorem Triangular.flow_le_capacity (T : Triangular) (k : ℝ) : T.flow k ≤ T.capacity := by
  rcases le_total k T.criticalDensity with hk | hk
  · rw [T.flow_of_le_criticalDensity k hk]
    exact mul_le_mul_of_nonneg_left hk T.freeFlowSpeed_pos.le
  · rw [T.flow_of_criticalDensity_le k hk, ← T.congestedBranch_criticalDensity]
    exact mul_le_mul_of_nonneg_left (by linarith) T.waveSpeed_pos.le

/-- **The triangular curve is a fundamental diagram.** -/
noncomputable def Triangular.toFundamentalDiagram (T : Triangular) : FundamentalDiagram where
  flow := T.flow
  jamDensity := T.jamDensity
  jamDensity_pos := T.jamDensity_pos
  flow_nonneg := fun k h0 h1 =>
    le_min (mul_nonneg T.freeFlowSpeed_pos.le h0)
      (mul_nonneg T.waveSpeed_pos.le (sub_nonneg.mpr h1))
  flow_zero := by
    rw [T.flow_of_le_criticalDensity 0 T.criticalDensity_pos.le, mul_zero]
  flow_jamDensity := by
    rw [T.flow_of_criticalDensity_le _ T.criticalDensity_lt_jamDensity.le, sub_self, mul_zero]
  flow_bounded := ⟨T.capacity, fun k _ _ => T.flow_le_capacity k⟩

/-- **The capacity of the triangular diagram is `v_f k_c`**: the capacity derived from the curve
equals the textbook formula. -/
theorem Triangular.toFundamentalDiagram_capacity (T : Triangular) :
    T.toFundamentalDiagram.capacity = T.capacity := by
  apply le_antisymm
  · exact T.toFundamentalDiagram.capacity_le _ fun k _ _ => T.flow_le_capacity k
  · have h := T.toFundamentalDiagram.flow_le_capacity T.criticalDensity
      T.criticalDensity_pos.le T.criticalDensity_lt_jamDensity.le
    rwa [show T.toFundamentalDiagram.flow T.criticalDensity = T.capacity from
      T.flow_criticalDensity] at h

/-- The meeting point of the two branches is a critical density of the triangular diagram. -/
theorem Triangular.isCriticalDensity (T : Triangular) :
    T.toFundamentalDiagram.IsCriticalDensity T.criticalDensity :=
  ⟨T.criticalDensity_pos.le, T.criticalDensity_lt_jamDensity.le, by
    rw [T.toFundamentalDiagram_capacity]; exact T.flow_criticalDensity⟩

/-- The triangular diagram is continuous. -/
theorem Triangular.isContinuous (T : Triangular) : T.toFundamentalDiagram.IsContinuous :=
  ((continuous_const.mul continuous_id).min
    (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn

/-- The triangular diagram is concave. -/
theorem Triangular.isConcave (T : Triangular) : T.toFundamentalDiagram.IsConcave := by
  have h1 : ConcaveOn ℝ (Set.Icc 0 T.jamDensity) fun k => T.freeFlowSpeed * k :=
    ⟨convex_Icc _ _, fun x _ y _ a b _ _ _ => le_of_eq (by simp only [smul_eq_mul]; ring)⟩
  have h2 : ConcaveOn ℝ (Set.Icc 0 T.jamDensity) fun k => T.waveSpeed * (T.jamDensity - k) :=
    ⟨convex_Icc _ _, fun x _ y _ a b _ _ hab => le_of_eq (by
      simp only [smul_eq_mul]
      linear_combination (T.waveSpeed * T.jamDensity) * hab)⟩
  exact h1.inf h2

/-- Above zero density and up to the critical density, traffic on a triangular diagram travels at
the free-flow speed: `V(k) = v_f`. At `k = 0` the equilibrium speed of the diagram is `0` by
Lean's division by zero. -/
theorem Triangular.toFundamentalDiagram_speed_of_le_criticalDensity (T : Triangular) (k : ℝ)
    (h0 : 0 < k) (hk : k ≤ T.criticalDensity) :
    T.toFundamentalDiagram.speed k = T.freeFlowSpeed := by
  rw [FundamentalDiagram.speed, show T.toFundamentalDiagram.flow k = T.flow k from rfl,
    T.flow_of_le_criticalDensity k hk, mul_div_cancel_right₀ _ h0.ne']

/-- **The triangular diagram has exactly one critical density**, the meeting point of its two
branches. -/
theorem Triangular.isCriticalDensity_iff (T : Triangular) (k : ℝ) :
    T.toFundamentalDiagram.IsCriticalDensity k ↔ k = T.criticalDensity := by
  constructor
  · rintro ⟨_, _, h⟩
    rw [T.toFundamentalDiagram_capacity] at h
    have h' : T.flow k = T.capacity := h
    rcases lt_trichotomy k T.criticalDensity with hlt | heq | hgt
    · rw [T.flow_of_le_criticalDensity k hlt.le, Triangular.capacity] at h'
      exact mul_left_cancel₀ T.freeFlowSpeed_pos.ne' h'
    · exact heq
    · rw [T.flow_of_criticalDensity_le k hgt.le, ← T.congestedBranch_criticalDensity] at h'
      have := mul_left_cancel₀ T.waveSpeed_pos.ne' h'
      linarith
  · rintro rfl
    exact T.isCriticalDensity

/-- The free-flow regime of the triangular diagram is the densities from `0` to `k_c`. -/
theorem Triangular.isFreeFlow_iff (T : Triangular) (k : ℝ) :
    T.toFundamentalDiagram.IsFreeFlow k ↔ 0 ≤ k ∧ k ≤ T.criticalDensity := by
  constructor
  · rintro ⟨kc, hkc, h0, hk⟩
    rw [(T.isCriticalDensity_iff kc).mp hkc] at hk
    exact ⟨h0, hk⟩
  · rintro ⟨h0, hk⟩
    exact ⟨_, T.isCriticalDensity, h0, hk⟩

/-- The congested regime of the triangular diagram is the densities from `k_c` to `k_j`. -/
theorem Triangular.isCongested_iff (T : Triangular) (k : ℝ) :
    T.toFundamentalDiagram.IsCongested k ↔ T.criticalDensity ≤ k ∧ k ≤ T.jamDensity := by
  constructor
  · rintro ⟨kc, hkc, hk, h1⟩
    rw [(T.isCriticalDensity_iff kc).mp hkc] at hk
    exact ⟨hk, h1⟩
  · rintro ⟨hk, h1⟩
    exact ⟨_, T.isCriticalDensity, hk, h1⟩

/-- Below the critical density the triangular curve has slope `v_f`. -/
theorem Triangular.hasDerivAt_flow_of_lt (T : Triangular) (k : ℝ) (hk : k < T.criticalDensity) :
    HasDerivAt T.flow T.freeFlowSpeed k := by
  have heq : T.flow =ᶠ[nhds k] fun x => T.freeFlowSpeed * x := by
    filter_upwards [Iio_mem_nhds hk] with x hx
    exact T.flow_of_le_criticalDensity x (le_of_lt hx)
  have h : HasDerivAt (fun x => T.freeFlowSpeed * x) (T.freeFlowSpeed * 1) k :=
    (hasDerivAt_id' k).const_mul _
  rw [mul_one] at h
  exact h.congr_of_eventuallyEq heq

/-- Above the critical density the triangular curve has slope `−w`. -/
theorem Triangular.hasDerivAt_flow_of_gt (T : Triangular) (k : ℝ) (hk : T.criticalDensity < k) :
    HasDerivAt T.flow (-T.waveSpeed) k := by
  have heq : T.flow =ᶠ[nhds k] fun x => T.waveSpeed * (T.jamDensity - x) := by
    filter_upwards [Ioi_mem_nhds hk] with x hx
    exact T.flow_of_criticalDensity_le x (le_of_lt hx)
  have h : HasDerivAt (fun x => T.waveSpeed * (T.jamDensity - x)) (T.waveSpeed * -1) k :=
    ((hasDerivAt_id' k).const_sub T.jamDensity).const_mul _
  rw [mul_neg_one] at h
  exact h.congr_of_eventuallyEq heq

/-- Below the critical density, waves on a triangular diagram travel forward at the free-flow
speed. -/
theorem Triangular.toFundamentalDiagram_waveSpeed_of_lt (T : Triangular) (k : ℝ)
    (hk : k < T.criticalDensity) : T.toFundamentalDiagram.waveSpeed k = T.freeFlowSpeed :=
  (T.hasDerivAt_flow_of_lt k hk).deriv

/-- Above the critical density, waves on a triangular diagram travel backward at the speed `w`. -/
theorem Triangular.toFundamentalDiagram_waveSpeed_of_gt (T : Triangular) (k : ℝ)
    (hk : T.criticalDensity < k) : T.toFundamentalDiagram.waveSpeed k = -T.waveSpeed :=
  (T.hasDerivAt_flow_of_gt k hk).deriv

/-- The free-flow speed derived from the triangular curve is the parameter `v_f`. -/
theorem Triangular.toFundamentalDiagram_freeFlowSpeed (T : Triangular) :
    T.toFundamentalDiagram.freeFlowSpeed = T.freeFlowSpeed :=
  (T.hasDerivAt_flow_of_lt 0 T.criticalDensity_pos).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici)

/-- **The triangular curve has a kink at the critical density**: it has no slope there, because
it rises at `v_f` on the left and falls at `w` on the right. -/
theorem Triangular.not_differentiableAt_flow_criticalDensity (T : Triangular) :
    ¬ DifferentiableAt ℝ T.flow T.criticalDensity := by
  intro hd
  have hl : HasDerivWithinAt T.flow T.freeFlowSpeed (Set.Iic T.criticalDensity)
      T.criticalDensity := by
    have h : HasDerivWithinAt (fun x => T.freeFlowSpeed * x) (T.freeFlowSpeed * 1)
        (Set.Iic T.criticalDensity) T.criticalDensity :=
      ((hasDerivAt_id' _).const_mul _).hasDerivWithinAt
    rw [mul_one] at h
    exact h.congr (fun x hx => T.flow_of_le_criticalDensity x hx)
      (T.flow_of_le_criticalDensity _ le_rfl)
  have hr : HasDerivWithinAt T.flow (-T.waveSpeed) (Set.Ici T.criticalDensity)
      T.criticalDensity := by
    have h : HasDerivWithinAt (fun x => T.waveSpeed * (T.jamDensity - x)) (T.waveSpeed * -1)
        (Set.Ici T.criticalDensity) T.criticalDensity :=
      (((hasDerivAt_id' _).const_sub T.jamDensity).const_mul _).hasDerivWithinAt
    rw [mul_neg_one] at h
    exact h.congr (fun x hx => T.flow_of_criticalDensity_le x hx)
      (T.flow_of_criticalDensity_le _ le_rfl)
  have e1 := (uniqueDiffOn_Iic T.criticalDensity _ Set.self_mem_Iic).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt hl
  have e2 := (uniqueDiffOn_Ici T.criticalDensity _ Set.self_mem_Ici).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt hr
  linarith [T.freeFlowSpeed_pos, T.waveSpeed_pos]

/-- At the critical density of a triangular diagram the wave speed `Q′(k)` does not exist, and Lean
returns `0`. A result that uses `FundamentalDiagram.waveSpeed` there says nothing about traffic. -/
theorem Triangular.toFundamentalDiagram_waveSpeed_criticalDensity (T : Triangular) :
    T.toFundamentalDiagram.waveSpeed T.criticalDensity = 0 :=
  deriv_zero_of_not_differentiableAt T.not_differentiableAt_flow_criticalDensity

/-- In free flow, a section with a triangular diagram can send its own flow: `D(k) = v_f k`. -/
theorem Triangular.demand_of_le_criticalDensity (T : Triangular) (k : ℝ) (h0 : 0 ≤ k)
    (hk : k ≤ T.criticalDensity) : T.toFundamentalDiagram.demand k = T.freeFlowSpeed * k := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, 0, ⟨le_rfl, h0⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      show T.flow x ≤ T.freeFlowSpeed * k
      rw [T.flow_of_le_criticalDensity x (hx.2.trans hk)]
      exact mul_le_mul_of_nonneg_left hx.2 T.freeFlowSpeed_pos.le
  · have h := T.toFundamentalDiagram.flow_le_demand k h0
      (hk.trans T.criticalDensity_lt_jamDensity.le)
    rwa [show T.toFundamentalDiagram.flow k = T.flow k from rfl,
      T.flow_of_le_criticalDensity k hk] at h

/-- In congestion, a section with a triangular diagram can send its capacity: `D(k) = q_max`. -/
theorem Triangular.demand_of_criticalDensity_le (T : Triangular) (k : ℝ)
    (hk : T.criticalDensity ≤ k) (h1 : k ≤ T.jamDensity) :
    T.toFundamentalDiagram.demand k = T.capacity := by
  apply le_antisymm
  · rw [← T.toFundamentalDiagram_capacity]
    exact T.toFundamentalDiagram.demand_le_capacity k (T.criticalDensity_pos.le.trans hk) h1
  · rw [← T.flow_criticalDensity]
    exact le_csSup
      (T.toFundamentalDiagram.bddAbove_flows.mono (Set.image_mono (Set.Icc_subset_Icc_right h1)))
      ⟨T.criticalDensity, ⟨T.criticalDensity_pos.le, hk⟩, rfl⟩

/-- In free flow, a section with a triangular diagram can receive its capacity: `S(k) = q_max`. -/
theorem Triangular.supply_of_le_criticalDensity (T : Triangular) (k : ℝ) (h0 : 0 ≤ k)
    (hk : k ≤ T.criticalDensity) : T.toFundamentalDiagram.supply k = T.capacity := by
  apply le_antisymm
  · rw [← T.toFundamentalDiagram_capacity]
    exact T.toFundamentalDiagram.supply_le_capacity k h0
      (hk.trans T.criticalDensity_lt_jamDensity.le)
  · rw [← T.flow_criticalDensity]
    exact le_csSup
      (T.toFundamentalDiagram.bddAbove_flows.mono (Set.image_mono (Set.Icc_subset_Icc_left h0)))
      ⟨T.criticalDensity, ⟨hk, T.criticalDensity_lt_jamDensity.le⟩, rfl⟩

/-- In congestion, a section with a triangular diagram can receive its own flow:
`S(k) = w (k_j − k)`. -/
theorem Triangular.supply_of_criticalDensity_le (T : Triangular) (k : ℝ)
    (hk : T.criticalDensity ≤ k) (h1 : k ≤ T.jamDensity) :
    T.toFundamentalDiagram.supply k = T.waveSpeed * (T.jamDensity - k) := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, k, ⟨le_rfl, h1⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      show T.flow x ≤ T.waveSpeed * (T.jamDensity - k)
      rw [T.flow_of_criticalDensity_le x (hk.trans hx.1)]
      exact mul_le_mul_of_nonneg_left (by linarith [hx.1]) T.waveSpeed_pos.le
  · have h := T.toFundamentalDiagram.flow_le_supply k (T.criticalDensity_pos.le.trans hk) h1
    rwa [show T.toFundamentalDiagram.flow k = T.flow k from rfl,
      T.flow_of_criticalDensity_le k hk] at h

/-- At densities from `0` to `k_j`, a section with a triangular diagram cannot send more than its
vehicles moving at the free-flow speed: `D(k) ≤ v_f k`. -/
theorem Triangular.demand_le (T : Triangular) (k : ℝ) (h0 : 0 ≤ k) (h1 : k ≤ T.jamDensity) :
    T.toFundamentalDiagram.demand k ≤ T.freeFlowSpeed * k := by
  rcases le_total k T.criticalDensity with hk | hk
  · exact (T.demand_of_le_criticalDensity k h0 hk).le
  · rw [T.demand_of_criticalDensity_le k hk h1]
    exact mul_le_mul_of_nonneg_left hk T.freeFlowSpeed_pos.le

/-- At densities from `0` to `k_j`, a section with a triangular diagram cannot receive more than
its empty space filled at the wave speed: `S(k) ≤ w (k_j − k)`. -/
theorem Triangular.supply_le (T : Triangular) (k : ℝ) (h0 : 0 ≤ k) (h1 : k ≤ T.jamDensity) :
    T.toFundamentalDiagram.supply k ≤ T.waveSpeed * (T.jamDensity - k) := by
  rcases le_total k T.criticalDensity with hk | hk
  · rw [T.supply_of_le_criticalDensity k h0 hk, ← T.congestedBranch_criticalDensity]
    exact mul_le_mul_of_nonneg_left (by linarith) T.waveSpeed_pos.le
  · exact (T.supply_of_criticalDensity_le k hk h1).le

/-- On a triangular diagram, the interface between two free-flow states of different density
travels forward at the free-flow speed. -/
theorem Triangular.shockSpeed_of_freeFlow (T : Triangular) (a b : TrafficState)
    (ha : a.IsEquilibrium T.toFundamentalDiagram) (hb : b.IsEquilibrium T.toFundamentalDiagram)
    (hac : a.density ≤ T.criticalDensity) (hbc : b.density ≤ T.criticalDensity)
    (hne : a.density ≠ b.density) : shockSpeed a b = T.freeFlowSpeed := by
  have h1 : a.flow = T.freeFlowSpeed * a.density := by
    rw [ha.2]; exact T.flow_of_le_criticalDensity _ hac
  have h2 : b.flow = T.freeFlowSpeed * b.density := by
    rw [hb.2]; exact T.flow_of_le_criticalDensity _ hbc
  have h : b.density - a.density ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [shockSpeed, h1, h2, ← mul_sub, mul_div_cancel_right₀ _ h]

/-- On a triangular diagram, the interface between two congested states of different density
travels backward at the wave speed `w`. -/
theorem Triangular.shockSpeed_of_congested (T : Triangular) (a b : TrafficState)
    (ha : a.IsEquilibrium T.toFundamentalDiagram) (hb : b.IsEquilibrium T.toFundamentalDiagram)
    (hac : T.criticalDensity ≤ a.density) (hbc : T.criticalDensity ≤ b.density)
    (hne : a.density ≠ b.density) : shockSpeed a b = -T.waveSpeed := by
  have h1 : a.flow = T.waveSpeed * (T.jamDensity - a.density) := by
    rw [ha.2]; exact T.flow_of_criticalDensity_le _ hac
  have h2 : b.flow = T.waveSpeed * (T.jamDensity - b.density) := by
    rw [hb.2]; exact T.flow_of_criticalDensity_le _ hbc
  have h : b.density - a.density ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [shockSpeed, h1, h2]
  field_simp
  ring

/-! ## 6. The kinematic wave model -/

/-- Uniform equilibrium traffic satisfies the kinematic wave equation. -/
theorem TrafficState.IsEquilibrium.isSmoothLWRSolution {s : TrafficState}
    {F : FundamentalDiagram} (h : s.IsEquilibrium F) : F.IsSmoothLWRSolution s.uniformCount := by
  intro x t
  have ht : HasDerivAt (fun τ => s.flow * τ - s.density * x) (s.flow * 1) t :=
    ((hasDerivAt_id t).const_mul s.flow).sub_const _
  have hx : HasDerivAt (fun ξ => s.flow * t - s.density * ξ) (-(s.density * 1)) x :=
    ((hasDerivAt_id x).const_mul s.density).const_sub _
  refine ⟨ht.differentiableAt, hx.differentiableAt, ?_, ?_⟩
  · rw [s.uniformCount_density]
    exact h.1
  · rw [s.uniformCount_flow, s.uniformCount_density]
    exact h.2

/-- For a stationary observer the relative capacity is the capacity: `R(0) = q_max`. -/
theorem FundamentalDiagram.relativeCapacity_zero (F : FundamentalDiagram) :
    F.relativeCapacity 0 = F.capacity := by
  simp [FundamentalDiagram.relativeCapacity, FundamentalDiagram.capacity]

/-- An observer moving at speed `v` through equilibrium traffic of density `k` is passed at the
rate `Q(k) − k v`, which never exceeds the relative capacity `R(v)`. -/
theorem FundamentalDiagram.le_relativeCapacity (F : FundamentalDiagram) (k v : ℝ)
    (h0 : 0 ≤ k) (h1 : k ≤ F.jamDensity) : F.flow k - k * v ≤ F.relativeCapacity v := by
  obtain ⟨M, hM⟩ := F.flow_bounded
  apply le_csSup
  · refine ⟨M + F.jamDensity * |v|, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hflow := hM x hx.1 hx.2
    have hobs : -(x * v) ≤ F.jamDensity * |v| :=
      calc -(x * v) = x * -v := by ring
        _ ≤ x * |v| := mul_le_mul_of_nonneg_left (neg_le_abs v) hx.1
        _ ≤ F.jamDensity * |v| := mul_le_mul_of_nonneg_right hx.2 (abs_nonneg v)
    show F.flow x - x * v ≤ M + F.jamDensity * |v|
    linarith
  · exact ⟨k, ⟨h0, h1⟩, rfl⟩

/-- **Uniform equilibrium traffic satisfies the minimum principle.** If the density `k` of the
state has a conjugate speed `v`, meaning an observer at speed `v` is passed at exactly the
relative capacity (`R(v) = Q(k) − k v`), then uniform traffic in that state is a solution of the
kinematic wave model. -/
theorem TrafficState.IsEquilibrium.isLWRSolution {s : TrafficState} {F : FundamentalDiagram}
    (h : s.IsEquilibrium F) (v : ℝ)
    (hv : F.relativeCapacity v = F.flow s.density - s.density * v) :
    F.IsLWRSolution s.uniformCount := by
  intro x a t hat
  have hpos : 0 < t - a := sub_pos.mpr hat
  constructor
  · refine ⟨x - v * (t - a), ?_⟩
    show s.flow * a - s.density * (x - v * (t - a))
        + (t - a) * F.relativeCapacity ((x - (x - v * (t - a))) / (t - a))
      = s.flow * t - s.density * x
    rw [sub_sub_cancel, mul_div_cancel_right₀ _ hpos.ne', hv, ← h.2]
    ring
  · rintro _ ⟨y, rfl⟩
    show s.flow * t - s.density * x
      ≤ s.flow * a - s.density * y + (t - a) * F.relativeCapacity ((x - y) / (t - a))
    have hR := F.le_relativeCapacity s.density ((x - y) / (t - a)) s.density_nonneg h.1
    rw [← h.2] at hR
    have hmul := mul_le_mul_of_nonneg_left hR hpos.le
    have e : (t - a) * (s.flow - s.density * ((x - y) / (t - a)))
        = (t - a) * s.flow - s.density * (x - y) := by
      field_simp
    linarith

/-- On a triangular diagram, an observer at the free-flow speed is passed by no one:
`R(v_f) = 0`. -/
theorem Triangular.relativeCapacity_freeFlowSpeed (T : Triangular) :
    T.toFundamentalDiagram.relativeCapacity T.freeFlowSpeed = 0 := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, 0, ⟨le_rfl, T.jamDensity_pos.le⟩, rfl⟩
    · rintro _ ⟨k, _, rfl⟩
      show T.flow k - k * T.freeFlowSpeed ≤ 0
      have : T.flow k ≤ T.freeFlowSpeed * k := min_le_left _ _
      linarith [mul_comm k T.freeFlowSpeed]
  · have h := T.toFundamentalDiagram.le_relativeCapacity 0 T.freeFlowSpeed le_rfl
      T.jamDensity_pos.le
    rwa [T.toFundamentalDiagram.flow_zero, zero_mul, sub_zero] at h

/-- Uniform free-flow traffic on a triangular diagram is a kinematic wave solution. -/
theorem Triangular.isLWRSolution_of_freeFlow (T : Triangular) (s : TrafficState)
    (h : s.IsEquilibrium T.toFundamentalDiagram) (hc : s.density ≤ T.criticalDensity) :
    T.toFundamentalDiagram.IsLWRSolution s.uniformCount := by
  apply h.isLWRSolution T.freeFlowSpeed
  rw [T.relativeCapacity_freeFlowSpeed,
    show T.toFundamentalDiagram.flow s.density = T.flow s.density from rfl,
    T.flow_of_le_criticalDensity _ hc]
  ring

/-- On a triangular diagram, an observer moving backward at the wave speed is passed at the rate
`w k_j` in congested traffic, and at no greater rate in free flow: `R(−w) = w k_j`. -/
theorem Triangular.relativeCapacity_neg_waveSpeed (T : Triangular) :
    T.toFundamentalDiagram.relativeCapacity (-T.waveSpeed) = T.waveSpeed * T.jamDensity := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, 0, ⟨le_rfl, T.jamDensity_pos.le⟩, rfl⟩
    · rintro _ ⟨k, _, rfl⟩
      show T.flow k - k * -T.waveSpeed ≤ T.waveSpeed * T.jamDensity
      have : T.flow k ≤ T.waveSpeed * (T.jamDensity - k) := min_le_right _ _
      linarith
  · have h := T.toFundamentalDiagram.le_relativeCapacity T.jamDensity (-T.waveSpeed)
      T.jamDensity_pos.le le_rfl
    have hz : T.toFundamentalDiagram.flow T.jamDensity = 0 := T.toFundamentalDiagram.flow_jamDensity
    rw [hz] at h
    linarith

/-- Uniform congested traffic on a triangular diagram is a kinematic wave solution. -/
theorem Triangular.isLWRSolution_of_congested (T : Triangular) (s : TrafficState)
    (h : s.IsEquilibrium T.toFundamentalDiagram) (hc : T.criticalDensity ≤ s.density) :
    T.toFundamentalDiagram.IsLWRSolution s.uniformCount := by
  apply h.isLWRSolution (-T.waveSpeed)
  rw [T.relativeCapacity_neg_waveSpeed,
    show T.toFundamentalDiagram.flow s.density = T.flow s.density from rfl,
    T.flow_of_criticalDensity_le _ hc]
  ring

/-- **Every uniform equilibrium state of a triangular diagram is a kinematic wave solution**,
free-flowing or congested. -/
theorem Triangular.isLWRSolution_uniformCount (T : Triangular) (s : TrafficState)
    (h : s.IsEquilibrium T.toFundamentalDiagram) :
    T.toFundamentalDiagram.IsLWRSolution s.uniformCount := by
  rcases le_total s.density T.criticalDensity with hc | hc
  · exact T.isLWRSolution_of_freeFlow s h hc
  · exact T.isLWRSolution_of_congested s h hc

/-- **The minimum principle determines the future.** Two kinematic wave solutions that agree
everywhere on the road at one time agree at every later time. -/
theorem FundamentalDiagram.IsLWRSolution.eq_of_eq_at {F : FundamentalDiagram}
    {N₁ N₂ : CumulativeCount} (h₁ : F.IsLWRSolution N₁) (h₂ : F.IsLWRSolution N₂) (s : ℝ)
    (h : ∀ y, N₁.count y s = N₂.count y s) (x t : ℝ) (hst : s < t) :
    N₁.count x t = N₂.count x t := by
  have e : (Set.range fun y => N₁.count y s + (t - s) * F.relativeCapacity ((x - y) / (t - s)))
      = Set.range fun y => N₂.count y s + (t - s) * F.relativeCapacity ((x - y) / (t - s)) := by
    simp only [h]
  have h1 := h₁ x s t hst
  rw [e] at h1
  exact h1.unique (h₂ x s t hst)

/-- The lower envelope of two cumulative counts: at every point of the time–space plane, the
smaller of the two.

Source: G. F. Newell, "A simplified theory of kinematic waves in highway traffic". -/
def CumulativeCount.lowerEnvelope (N₁ N₂ : CumulativeCount) : CumulativeCount where
  count := fun x t => min (N₁.count x t) (N₂.count x t)
  count_monotone_in_time := fun x =>
    (N₁.count_monotone_in_time x).min (N₂.count_monotone_in_time x)
  count_antitone_in_space := fun t =>
    (N₁.count_antitone_in_space t).min (N₂.count_antitone_in_space t)

/-- **The lower envelope of two kinematic wave solutions is a kinematic wave solution.** This is
Newell's rule for combining solutions. The minimum principle takes a least value over paths, and
a least value of least values is again one. The proof does not use concavity, but
`FundamentalDiagram.IsLWRSolution` is the kinematic wave model only for a concave diagram, so the
result has its traffic meaning there. -/
theorem FundamentalDiagram.IsLWRSolution.lowerEnvelope {F : FundamentalDiagram}
    {N₁ N₂ : CumulativeCount} (h₁ : F.IsLWRSolution N₁) (h₂ : F.IsLWRSolution N₂) :
    F.IsLWRSolution (N₁.lowerEnvelope N₂) := by
  intro x s t hst
  obtain ⟨⟨y₁, hy₁⟩, hl₁⟩ := h₁ x s t hst
  obtain ⟨⟨y₂, hy₂⟩, hl₂⟩ := h₂ x s t hst
  have hy₁' : N₁.count y₁ s + (t - s) * F.relativeCapacity ((x - y₁) / (t - s))
      = N₁.count x t := hy₁
  have hy₂' : N₂.count y₂ s + (t - s) * F.relativeCapacity ((x - y₂) / (t - s))
      = N₂.count x t := hy₂
  constructor
  · rcases le_total (N₁.count x t) (N₂.count x t) with h | h
    · have hb : N₂.count x t
          ≤ N₂.count y₁ s + (t - s) * F.relativeCapacity ((x - y₁) / (t - s)) :=
        hl₂ ⟨y₁, rfl⟩
      refine ⟨y₁, ?_⟩
      show min (N₁.count y₁ s) (N₂.count y₁ s)
          + (t - s) * F.relativeCapacity ((x - y₁) / (t - s))
        = min (N₁.count x t) (N₂.count x t)
      rw [← min_add_add_right, hy₁', min_eq_left (h.trans hb), min_eq_left h]
    · have hb : N₁.count x t
          ≤ N₁.count y₂ s + (t - s) * F.relativeCapacity ((x - y₂) / (t - s)) :=
        hl₁ ⟨y₂, rfl⟩
      refine ⟨y₂, ?_⟩
      show min (N₁.count y₂ s) (N₂.count y₂ s)
          + (t - s) * F.relativeCapacity ((x - y₂) / (t - s))
        = min (N₁.count x t) (N₂.count x t)
      rw [← min_add_add_right, hy₂', min_eq_right (h.trans hb), min_eq_right h]
  · rintro _ ⟨y, rfl⟩
    show min (N₁.count x t) (N₂.count x t)
      ≤ min (N₁.count y s) (N₂.count y s) + (t - s) * F.relativeCapacity ((x - y) / (t - s))
    rw [← min_add_add_right]
    exact min_le_min (hl₁ ⟨y, rfl⟩) (hl₂ ⟨y, rfl⟩)

/-- **The lower envelope of two uniform equilibrium counts is a kinematic wave solution**, on a
triangular diagram. When the two densities differ, the lighter state is upstream and meets the
denser state across an interface that moves at the shock speed
(`TrafficState.uniformCount_le_iff`). When the lighter state is below the critical density and the
denser state is above it, the interface is a shock, the back of a queue. The reverse arrangement,
with the denser state upstream, is not this envelope and is not covered. -/
theorem Triangular.isLWRSolution_shock (T : Triangular) (a b : TrafficState)
    (ha : a.IsEquilibrium T.toFundamentalDiagram) (hb : b.IsEquilibrium T.toFundamentalDiagram) :
    T.toFundamentalDiagram.IsLWRSolution (a.uniformCount.lowerEnvelope b.uniformCount) :=
  (T.isLWRSolution_uniformCount a ha).lowerEnvelope (T.isLWRSolution_uniformCount b hb)

/-! ## 7. Trajectories and car following -/

/-- A vehicle traveling at constant speed `v` from position `x₀` at time `0`. -/
def Trajectory.uniform (v x₀ : ℝ) (hv : 0 ≤ v) : Trajectory where
  position := fun t => x₀ + v * t
  position_monotone := fun a b hab => by
    show x₀ + v * a ≤ x₀ + v * b
    have := mul_le_mul_of_nonneg_left hab hv
    linarith

/-- **A steady platoon obeys Newell's rule.** A vehicle that follows a leader moving at constant
speed `0 ≤ v ≤ v_f`, at the spacing `d + τ v`, satisfies Newell's car-following rule. -/
theorem Newell.isFollower_uniform (P : Newell) (v x₀ : ℝ) (hv : 0 ≤ v)
    (hvf : v ≤ P.freeFlowSpeed) :
    P.IsFollower (Trajectory.uniform v (x₀ - P.equilibriumSpacing v) hv)
      (Trajectory.uniform v x₀ hv) := by
  intro t
  show x₀ - (P.jamSpacing + P.timeShift * v) + v * (t + P.timeShift)
    = min (x₀ - (P.jamSpacing + P.timeShift * v) + v * t + P.freeFlowSpeed * P.timeShift)
        (x₀ + v * t - P.jamSpacing)
  rw [min_eq_right]
  · ring
  · have := mul_le_mul_of_nonneg_right hvf P.timeShift_pos.le
    linarith

/-- **Traffic at Newell's spacing lies on the congested branch of the triangular diagram.**
Vehicles traveling at speed `v` at Newell's spacing `s = d + τ v` have density `k = 1 / s` and
flow `v / s`, and that flow equals `w (k_j − k)` for the triangular diagram that corresponds to
Newell's model (`Newell.toTriangular`). For `0 ≤ v ≤ v_f` the density is at or above the critical
density, and `w (k_j − k)` is the congested branch of the diagram. Above `v_f` the identity still
holds, but the state is not on the diagram. -/
theorem Newell.flow_eq_congestedBranch (P : Newell) (v : ℝ) (hv : 0 ≤ v) :
    1 / P.equilibriumSpacing v * v
      = P.toTriangular.waveSpeed * (P.toTriangular.jamDensity - 1 / P.equilibriumSpacing v) := by
  have hd := P.jamSpacing_pos
  have hτ := P.timeShift_pos
  have hs : 0 < P.jamSpacing + P.timeShift * v := by positivity
  show 1 / (P.jamSpacing + P.timeShift * v) * v
    = P.jamSpacing / P.timeShift * (1 / P.jamSpacing - 1 / (P.jamSpacing + P.timeShift * v))
  field_simp
  ring

/-- A vehicle on a uniform trajectory travels at its constant speed. -/
theorem Trajectory.uniform_speed (v x₀ : ℝ) (hv : 0 ≤ v) (t : ℝ) :
    (Trajectory.uniform v x₀ hv).speed t = v := by
  have h : HasDerivAt (fun t => x₀ + v * t) (v * 1) t :=
    ((hasDerivAt_id' t).const_mul v).const_add x₀
  show deriv (fun t => x₀ + v * t) t = v
  rw [h.deriv, mul_one]

/-- In the steady platoon of `Newell.isFollower_uniform` the spacing between follower and leader
is Newell's `d + τ v`. The follower is placed at that spacing, so this checks the construction. -/
theorem Newell.spacing_uniform (P : Newell) (v x₀ : ℝ) (hv : 0 ≤ v) (t : ℝ) :
    (Trajectory.uniform v (x₀ - P.equilibriumSpacing v) hv).spacing
      (Trajectory.uniform v x₀ hv) t = P.equilibriumSpacing v := by
  show x₀ + v * t - (x₀ - P.equilibriumSpacing v + v * t) = P.equilibriumSpacing v
  ring

/-- **In steady traffic below the desired speed, Newell's rule gives the spacing `d + τ v`.** If a
driver obeys the rule at a constant speed `v < v_f` behind a leader at the same speed, the spacing
is `d + τ v`. This is the converse of `Newell.isFollower_uniform`. At `v = v_f` the rule also allows
every larger spacing, because the driver is then in free flow. -/
theorem Newell.spacing_of_isFollower_uniform (P : Newell) (v x₀ x₁ : ℝ) (hv : 0 ≤ v)
    (hlt : v < P.freeFlowSpeed)
    (h : P.IsFollower (Trajectory.uniform v x₁ hv) (Trajectory.uniform v x₀ hv)) (t : ℝ) :
    (Trajectory.uniform v x₁ hv).spacing (Trajectory.uniform v x₀ hv) t
      = P.equilibriumSpacing v := by
  have h0 : x₁ + v * (t + P.timeShift)
    = min (x₁ + v * t + P.freeFlowSpeed * P.timeShift) (x₀ + v * t - P.jamSpacing) := h t
  have h1 := mul_lt_mul_of_pos_right hlt P.timeShift_pos
  show x₀ + v * t - (x₁ + v * t) = P.jamSpacing + P.timeShift * v
  rcases min_choice (x₁ + v * t + P.freeFlowSpeed * P.timeShift) (x₀ + v * t - P.jamSpacing)
    with h2 | h2 <;> rw [h2] at h0 <;> linarith

/-- Spacing is gap plus the leader's length. -/
theorem Trajectory.gap_add_leaderLength (follower leader : Trajectory) (leaderLength t : ℝ) :
    follower.gap leader leaderLength t + leaderLength = follower.spacing leader t := by
  rw [Trajectory.gap, sub_add_cancel]

/-! ## 8. Queueing at a bottleneck -/

/-- The queue length is never negative. -/
theorem BottleneckQueue.length_nonneg (B : BottleneckQueue) (t : ℝ) : 0 ≤ B.length t :=
  sub_nonneg.mpr (B.departures_le_arrivals t)

/-- **No queue forms when the arrival rate is at or below the capacity.** In a point queue with a
constant arrival rate that does not exceed the capacity `μ`, vehicles depart as they arrive. -/
theorem BottleneckQueue.IsPointQueue.departures_eq_arrivals {B : BottleneckQueue} {μ rate : ℝ}
    (h : B.IsPointQueue μ) (hA : ∀ t, B.arrivals t = rate * t) (hr : rate ≤ μ) (t : ℝ) :
    B.departures t = B.arrivals t := by
  apply (h t).unique
  refine IsLeast.isGLB ⟨⟨t, Set.mem_Iic.mpr le_rfl, by simp⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  show B.arrivals t ≤ B.arrivals u + μ * (t - u)
  rw [hA, hA]
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (Set.mem_Iic.mp hu))]

/-- In a point queue with a constant arrival rate that does not exceed the capacity `μ`, the queue
length is zero. -/
theorem BottleneckQueue.IsPointQueue.length_eq_zero {B : BottleneckQueue} {μ rate : ℝ}
    (h : B.IsPointQueue μ) (hA : ∀ t, B.arrivals t = rate * t) (hr : rate ≤ μ) (t : ℝ) :
    B.length t = 0 := by
  rw [BottleneckQueue.length, h.departures_eq_arrivals hA hr t, sub_self]

/-- **When the arrival rate is at or above the capacity, vehicles depart at the capacity.** In a
point queue of capacity `μ`, if vehicles start to arrive at time `0` at a constant rate `λ ≥ μ`,
they depart at the rate `μ`: `D(t) = μ t` for `t ≥ 0`. A queue forms when `λ > μ`. -/
theorem BottleneckQueue.IsPointQueue.departures_of_oversaturated {B : BottleneckQueue}
    {μ rate : ℝ} (h : B.IsPointQueue μ) (hA : ∀ t, B.arrivals t = rate * max t 0)
    (hμ : 0 ≤ μ) (hr : μ ≤ rate) (t : ℝ) : B.departures t = μ * max t 0 := by
  apply (h t).unique
  refine IsLeast.isGLB ⟨⟨min t 0, Set.mem_Iic.mpr (min_le_left _ _), ?_⟩, ?_⟩
  · show B.arrivals (min t 0) + μ * (t - min t 0) = μ * max t 0
    rw [hA]
    rcases le_total t 0 with ht | ht
    · rw [min_eq_left ht, max_eq_right ht]
      ring
    · rw [min_eq_right ht, max_self, max_eq_left ht]
      ring
  · rintro _ ⟨u, hu, rfl⟩
    have hut : u ≤ t := Set.mem_Iic.mp hu
    show μ * max t 0 ≤ B.arrivals u + μ * (t - u)
    rw [hA]
    rcases le_total u 0 with hu0 | hu0
    · rw [max_eq_right hu0, mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) hμ
    · rw [max_eq_left hu0, max_eq_left (hu0.trans hut)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) hu0]

/-- **The queue grows at the excess of the arrival rate over the capacity**: in a point queue of
capacity `μ`, if vehicles start to arrive at time `0` at a constant rate `λ ≥ μ`, the queue length
is `(λ − μ) t` for `t ≥ 0`. -/
theorem BottleneckQueue.IsPointQueue.length_of_oversaturated {B : BottleneckQueue}
    {μ rate : ℝ} (h : B.IsPointQueue μ) (hA : ∀ t, B.arrivals t = rate * max t 0)
    (hμ : 0 ≤ μ) (hr : μ ≤ rate) (t : ℝ) : B.length t = (rate - μ) * max t 0 := by
  rw [BottleneckQueue.length, h.departures_of_oversaturated hA hμ hr t, hA]
  ring

/-- In a point queue of capacity `μ > 0`, if vehicles start to arrive at time `0` at a constant
rate `λ ≥ μ`, the delay of the vehicle that arrives at time `t ≥ 0` is `(λ − μ) t / μ`: the queue
it finds, `(λ − μ) t`, served at the rate `μ`. -/
theorem BottleneckQueue.IsPointQueue.delay_of_oversaturated {B : BottleneckQueue}
    {μ rate : ℝ} (h : B.IsPointQueue μ) (hA : ∀ t, B.arrivals t = rate * max t 0)
    (hμ : 0 < μ) (hr : μ ≤ rate) (t : ℝ) (ht : 0 ≤ t) :
    B.delay t = (rate - μ) / μ * t := by
  have hD := fun u => h.departures_of_oversaturated hA hμ.le hr u
  have hw0 : 0 ≤ (rate - μ) / μ * t := mul_nonneg (div_nonneg (sub_nonneg.mpr hr) hμ.le) ht
  have hset : {w | 0 ≤ w ∧ B.arrivals t ≤ B.departures (t + w)}
      = Set.Ici ((rate - μ) / μ * t) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    rw [hA, hD, max_eq_left ht, div_mul_eq_mul_div, div_le_iff₀ hμ]
    constructor
    · rintro ⟨hw, hle⟩
      rw [max_eq_left (by linarith)] at hle
      linarith
    · intro hw
      have hw' : 0 ≤ w :=
        nonneg_of_mul_nonneg_left ((mul_nonneg (sub_nonneg.mpr hr) ht).trans hw) hμ
      refine ⟨hw', ?_⟩
      rw [max_eq_left (by linarith)]
      linarith
  rw [BottleneckQueue.delay, hset, csInf_Ici]

/-- In a point queue of capacity `μ`, if vehicles start to arrive at time `0` at a constant rate
`λ ≥ μ`, the total delay accumulated from time `0` to time `T ≥ 0` is the area of the triangle
between the arrival and departure curves: `(λ − μ) T² / 2`. -/
theorem BottleneckQueue.IsPointQueue.totalDelay_of_oversaturated {B : BottleneckQueue}
    {μ rate : ℝ} (h : B.IsPointQueue μ) (hA : ∀ t, B.arrivals t = rate * max t 0)
    (hμ : 0 ≤ μ) (hr : μ ≤ rate) (T : ℝ) (hT : 0 ≤ T) :
    B.totalDelay 0 T = (rate - μ) * T ^ 2 / 2 := by
  have hlen : ∀ t ∈ Set.uIcc 0 T, B.length t = (rate - μ) * t := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    rw [h.length_of_oversaturated hA hμ hr t, max_eq_left ht.1]
  rw [BottleneckQueue.totalDelay, intervalIntegral.integral_congr hlen,
    intervalIntegral.integral_const_mul, integral_id]
  ring

/-- After vehicles start to arrive at the constant rate `λ`, the arrival rate is `λ`. -/
theorem BottleneckQueue.arrivalRate_of_pos {B : BottleneckQueue} {rate : ℝ}
    (hA : ∀ t, B.arrivals t = rate * max t 0) (t : ℝ) (ht : 0 < t) : B.arrivalRate t = rate := by
  have heq : B.arrivals =ᶠ[nhds t] fun u => rate * u := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [hA, max_eq_left (le_of_lt hu)]
  have hd : HasDerivAt (fun u => rate * u) (rate * 1) t := (hasDerivAt_id' t).const_mul rate
  rw [BottleneckQueue.arrivalRate, heq.deriv_eq, hd.deriv, mul_one]

/-- **At an oversaturated point queue, vehicles depart at the capacity `μ`**: when vehicles arrive
at a constant rate `λ ≥ μ` from time `0`, the departure rate at every later time is `μ`. -/
theorem BottleneckQueue.IsPointQueue.departureRate_of_oversaturated {B : BottleneckQueue}
    {μ rate : ℝ} (h : B.IsPointQueue μ) (hA : ∀ t, B.arrivals t = rate * max t 0)
    (hμ : 0 ≤ μ) (hr : μ ≤ rate) (t : ℝ) (ht : 0 < t) : B.departureRate t = μ := by
  have heq : B.departures =ᶠ[nhds t] fun u => μ * u := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [h.departures_of_oversaturated hA hμ hr u, max_eq_left (le_of_lt hu)]
  have hd : HasDerivAt (fun u => μ * u) (μ * 1) t := (hasDerivAt_id' t).const_mul μ
  rw [BottleneckQueue.departureRate, heq.deriv_eq, hd.deriv, mul_one]

/-! ## 9. The cell transmission model -/

/-- With a density from `0` to `k_j` on each side, the flow across a boundary is never negative. -/
theorem FundamentalDiagram.boundaryFlow_nonneg (F : FundamentalDiagram) (kUp kDown : ℝ)
    (hu0 : 0 ≤ kUp) (hu1 : kUp ≤ F.jamDensity) (hd0 : 0 ≤ kDown) (hd1 : kDown ≤ F.jamDensity) :
    0 ≤ F.boundaryFlow kUp kDown :=
  le_min (F.demand_nonneg kUp hu0 hu1) (F.supply_nonneg kDown hd0 hd1)

/-- With an upstream density from `0` to `k_j`, the flow across a boundary never exceeds the
capacity. -/
theorem FundamentalDiagram.boundaryFlow_le_capacity (F : FundamentalDiagram) (kUp kDown : ℝ)
    (hu0 : 0 ≤ kUp) (hu1 : kUp ≤ F.jamDensity) : F.boundaryFlow kUp kDown ≤ F.capacity :=
  (min_le_left _ _).trans (F.demand_le_capacity kUp hu0 hu1)

/-- **The cell transmission model conserves vehicles**, for any diagram. Over one time step, the
number of vehicles in a stretch of `n` consecutive cells, from cell `a` on, changes by the number
that enter at its upstream end minus the number that leave at its downstream end. -/
theorem FundamentalDiagram.cellStep_conservation (F : FundamentalDiagram) (G : CellGrid)
    (k : ℤ → ℝ) (a : ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (F.cellStep G k (a + i) - k (a + i)) * G.cellLength
      = G.timeStep * (F.boundaryFlow (k (a - 1)) (k a)
          - F.boundaryFlow (k (a + n - 1)) (k (a + n))) := by
  have hx : G.cellLength ≠ 0 := G.cellLength_pos.ne'
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have e1 : a + ((m + 1 : ℕ) : ℤ) - 1 = a + m := by push_cast; ring
    have e2 : a + ((m + 1 : ℕ) : ℤ) = a + m + 1 := by push_cast; ring
    rw [e1, e2, FundamentalDiagram.cellStep]
    field_simp
    ring

/-- **Uniform traffic is a steady state of the cell transmission model**, for any diagram: if
every cell has the same density, one time step leaves every density unchanged. -/
theorem FundamentalDiagram.cellStep_const (F : FundamentalDiagram) (G : CellGrid) (κ : ℝ)
    (i : ℤ) : F.cellStep G (fun _ => κ) i = κ := by
  simp [FundamentalDiagram.cellStep]

/-- On a triangular diagram, the flow across a boundary with the same density on both sides is
the equilibrium flow of that density: `min (D(k), S(k)) = Q(k)`. -/
theorem Triangular.boundaryFlow_self (T : Triangular) (k : ℝ) (h0 : 0 ≤ k)
    (h1 : k ≤ T.jamDensity) : T.toFundamentalDiagram.boundaryFlow k k = T.flow k := by
  rw [FundamentalDiagram.boundaryFlow]
  rcases le_total k T.criticalDensity with hk | hk
  · rw [T.demand_of_le_criticalDensity k h0 hk, T.supply_of_le_criticalDensity k h0 hk,
      T.flow_of_le_criticalDensity k hk]
    exact min_eq_left (mul_le_mul_of_nonneg_left hk T.freeFlowSpeed_pos.le)
  · rw [T.demand_of_criticalDensity_le k hk h1, T.supply_of_criticalDensity_le k hk h1,
      T.flow_of_criticalDensity_le k hk, ← T.congestedBranch_criticalDensity]
    exact min_eq_right (mul_le_mul_of_nonneg_left (by linarith) T.waveSpeed_pos.le)

/-- **Under the Courant–Friedrichs–Lewy condition the cell transmission model keeps every density
between zero and the jam density**, on a triangular diagram. The condition is that neither a
vehicle at the free-flow speed nor a backward wave crosses more than one cell in one time step:
`v_f Δt ≤ Δx` and `w Δt ≤ Δx`. On cells of length `Δx = v_f Δt` the condition is `w ≤ v_f`. -/
theorem Triangular.cellStep_mem (T : Triangular) (G : CellGrid)
    (hv : T.freeFlowSpeed * G.timeStep ≤ G.cellLength)
    (hw : T.waveSpeed * G.timeStep ≤ G.cellLength)
    (k : ℤ → ℝ) (hk : ∀ j, 0 ≤ k j ∧ k j ≤ T.jamDensity) (i : ℤ) :
    0 ≤ T.toFundamentalDiagram.cellStep G k i ∧
      T.toFundamentalDiagram.cellStep G k i ≤ T.jamDensity := by
  have hx := G.cellLength_pos
  have hr : 0 ≤ G.timeStep / G.cellLength := (div_pos G.timeStep_pos hx).le
  have hrv : G.timeStep / G.cellLength * T.freeFlowSpeed ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hx]
    linarith [mul_comm G.timeStep T.freeFlowSpeed]
  have hrw : G.timeStep / G.cellLength * T.waveSpeed ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hx]
    linarith [mul_comm G.timeStep T.waveSpeed]
  have hin0 : 0 ≤ T.toFundamentalDiagram.boundaryFlow (k (i - 1)) (k i) :=
    T.toFundamentalDiagram.boundaryFlow_nonneg _ _ (hk _).1 (hk _).2 (hk _).1 (hk _).2
  have hout0 : 0 ≤ T.toFundamentalDiagram.boundaryFlow (k i) (k (i + 1)) :=
    T.toFundamentalDiagram.boundaryFlow_nonneg _ _ (hk _).1 (hk _).2 (hk _).1 (hk _).2
  have hin : T.toFundamentalDiagram.boundaryFlow (k (i - 1)) (k i)
      ≤ T.waveSpeed * (T.jamDensity - k i) :=
    (min_le_right _ _).trans (T.supply_le (k i) (hk i).1 (hk i).2)
  have hout : T.toFundamentalDiagram.boundaryFlow (k i) (k (i + 1)) ≤ T.freeFlowSpeed * k i :=
    (min_le_left _ _).trans (T.demand_le (k i) (hk i).1 (hk i).2)
  have a1 := mul_nonneg hr hin0
  have a2 := mul_nonneg hr hout0
  have a3 := mul_le_mul_of_nonneg_left hin hr
  have a4 := mul_le_mul_of_nonneg_left hout hr
  have a5 := mul_le_mul_of_nonneg_right hrv (hk i).1
  have a6 := mul_le_mul_of_nonneg_right hrw (sub_nonneg.mpr (hk i).2)
  rw [FundamentalDiagram.cellStep, mul_sub]
  constructor
  · nlinarith
  · nlinarith

/-- **In free flow the cell transmission model moves traffic one cell downstream per time
step.** The diagram is triangular, and a cell is as long as the distance covered at the free-flow
speed in one time step (`Δx = v_f Δt`). If every cell is in free flow, then each cell takes the
density of its upstream neighbor. Traffic advances at exactly `v_f`. -/
theorem Triangular.cellStep_of_freeFlow (T : Triangular) (G : CellGrid)
    (hG : G.cellLength = T.freeFlowSpeed * G.timeStep) (k : ℤ → ℝ)
    (hk : ∀ j, 0 ≤ k j ∧ k j ≤ T.criticalDensity) (i : ℤ) :
    T.toFundamentalDiagram.cellStep G k i = k (i - 1) := by
  have hy : ∀ j, T.toFundamentalDiagram.boundaryFlow (k j) (k (j + 1))
      = T.freeFlowSpeed * k j := by
    intro j
    rw [FundamentalDiagram.boundaryFlow, T.demand_of_le_criticalDensity _ (hk j).1 (hk j).2,
      T.supply_of_le_criticalDensity _ (hk (j + 1)).1 (hk (j + 1)).2]
    exact min_eq_left (mul_le_mul_of_nonneg_left (hk j).2 T.freeFlowSpeed_pos.le)
  have h1 := hy (i - 1)
  rw [sub_add_cancel] at h1
  have hv := T.freeFlowSpeed_pos.ne'
  have ht := G.timeStep_pos.ne'
  rw [FundamentalDiagram.cellStep, h1, hy i, hG]
  field_simp
  ring

/-- **In congestion the cell transmission model moves traffic states one cell upstream per time
step.** On a grid where a cell is as long as the distance covered by the backward wave in one
time step (`Δx = w Δt`), if every cell is congested then each cell takes the density of its
downstream neighbor. The state travels backward at exactly `w`.

When `w < v_f`, a vehicle at the free-flow speed crosses more than one such cell in one time step,
so this grid is for congested traffic only. On cells of length `Δx = v_f Δt`, congested states do
not move by exactly one cell when `w < v_f`: a sharp change spreads over more and more cells. -/
theorem Triangular.cellStep_of_congested (T : Triangular) (G : CellGrid)
    (hG : G.cellLength = T.waveSpeed * G.timeStep) (k : ℤ → ℝ)
    (hk : ∀ j, T.criticalDensity ≤ k j ∧ k j ≤ T.jamDensity) (i : ℤ) :
    T.toFundamentalDiagram.cellStep G k i = k (i + 1) := by
  have hy : ∀ j, T.toFundamentalDiagram.boundaryFlow (k j) (k (j + 1))
      = T.waveSpeed * (T.jamDensity - k (j + 1)) := by
    intro j
    rw [FundamentalDiagram.boundaryFlow, T.demand_of_criticalDensity_le _ (hk j).1 (hk j).2,
      T.supply_of_criticalDensity_le _ (hk (j + 1)).1 (hk (j + 1)).2,
      ← T.congestedBranch_criticalDensity]
    exact min_eq_right
      (mul_le_mul_of_nonneg_left (by linarith [(hk (j + 1)).1]) T.waveSpeed_pos.le)
  have h1 := hy (i - 1)
  rw [sub_add_cancel] at h1
  have hw := T.waveSpeed_pos.ne'
  have ht := G.timeStep_pos.ne'
  rw [FundamentalDiagram.cellStep, h1, hy i, hG]
  field_simp
  ring

end FormalTraffic
