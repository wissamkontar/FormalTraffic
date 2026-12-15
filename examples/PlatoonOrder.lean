import FormalTraffic.Theorems

/-! # The order of the drivers in a platoon

An example of a result found and proved with the library by an AI agent (Claude Opus 5.5, Anthropic)
that was given the library. It is not part of the library.

The request to the agent was: "Find one consequence of the library that the library does not state
and that a traffic flow researcher would find worth knowing: something about how traffic behaves,
not a restatement of a definition. It should be simple enough to remember and to write in one
sentence. State it in Lean in terms of the library's definitions, and prove it. Before you run Lean
for the first time, write down the consequence that you set out to prove, and report it unchanged
[...]." The rest of the request told the agent how to run Lean, and to use only the two library
files and Mathlib, without the web.

The main theorem is `Newell.IsPlatoon.order_irrelevant`. It assumes that the trip of the last
vehicle starts somewhere in both platoons (`Trajectory.HasStart`). `Newell.IsFollower.isGLB`,
`Newell.IsPlatoon.isGLB` and `Newell.swap_two_drivers` assume the same, although their descriptions
do not say so. Without this condition the theorems are false, see `Newell.exists_two_followers`.

For congested traffic the result was known. It follows from Eq. 2 of G. F. Newell, "A simplified
car-following theory: a lower order model", which adds the displacements of the drivers along the
platoon.

The code is that of the agent. This opening description and the lines that place the code in the
namespace `FormalTraffic` were added, the import was renamed with the library, and four closing
lines that print the axioms used were removed. -/

namespace FormalTraffic

open scoped Pointwise

/-- The trip of the vehicle starts somewhere: the vehicle is never upstream of some point `x₀`.
A vehicle that stands in a queue until it departs is an example. -/
def Trajectory.HasStart (X : Trajectory) : Prop :=
  ∃ x₀, ∀ t, x₀ ≤ X.position t

/-- A platoon behind `leader`. The drivers follow one another in the order of the list, each by
Newell's rule with their own desired speed, time displacement and jam spacing, and `last` is the
trajectory of the last of them.

For vehicles of different lengths, take the rear bumper as the reference point of a trajectory.
The jam spacing of a driver is then the length of the driver's own vehicle plus the gap that the
driver leaves, so it stays with the driver when the order changes. -/
def Newell.IsPlatoon : List Newell → Trajectory → Trajectory → Prop
  | [], leader, last => last = leader
  | P :: Ps, leader, last =>
      ∃ x : Trajectory, P.IsFollower x leader ∧ Newell.IsPlatoon Ps x last

/-- The displacements (in time, in space) by which one driver can be set back from the trajectory
of the vehicle ahead: `m` is the number of steps `τ` driven at the desired speed since the driver
was last held up. -/
def Newell.shifts (P : Newell) : Set (ℝ × ℝ) :=
  Set.range fun m : ℕ => (((m : ℝ) + 1) * P.timeShift,
    (m : ℝ) * (P.freeFlowSpeed * P.timeShift) - P.jamSpacing)

/-- Each displacement of a driver gives an upper bound on the driver's position. -/
theorem Newell.IsFollower.le_shift {P : Newell} {x y : Trajectory} (h : P.IsFollower x y)
    (m : ℕ) : ∀ t, x.position t ≤ y.position (t - ((m : ℝ) + 1) * P.timeShift)
      + ((m : ℝ) * (P.freeFlowSpeed * P.timeShift) - P.jamSpacing) := by
  induction m with
  | zero =>
    intro t
    have h1 := h (t - P.timeShift)
    rw [sub_add_cancel] at h1
    have h2 := h1.le.trans (min_le_right _ _)
    have e : t - (((0 : ℕ) : ℝ) + 1) * P.timeShift = t - P.timeShift := by push_cast; ring
    rw [e]
    push_cast
    linarith
  | succ m ih =>
    intro t
    have h1 := h (t - P.timeShift)
    rw [sub_add_cancel] at h1
    have h2 := h1.le.trans (min_le_left _ _)
    have h3 := ih (t - P.timeShift)
    have e : t - P.timeShift - ((m : ℝ) + 1) * P.timeShift
        = t - (((m + 1 : ℕ) : ℝ) + 1) * P.timeShift := by push_cast; ring
    rw [e] at h3
    push_cast at h3 ⊢
    linarith

/-- The position of one follower is the least of the positions that the displacements allow. -/
theorem Newell.IsFollower.isGLB {P : Newell} {x y : Trajectory} (h : P.IsFollower x y)
    (hx : x.HasStart) (t : ℝ) :
    IsGLB ((fun w : ℝ × ℝ => y.position (t - w.1) + w.2) '' P.shifts) (x.position t) := by
  constructor
  · rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact h.le_shift m t
  · intro b hb
    have key : ∀ n : ℕ, min b (x.position (t - (n : ℝ) * P.timeShift)
        + (n : ℝ) * (P.freeFlowSpeed * P.timeShift)) ≤ x.position t := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        refine le_trans ?_ ih
        have h1 := h (t - ((n : ℝ) + 1) * P.timeShift)
        have e : t - ((n : ℝ) + 1) * P.timeShift + P.timeShift = t - (n : ℝ) * P.timeShift := by
          ring
        rw [e] at h1
        have hb' : b ≤ y.position (t - ((n : ℝ) + 1) * P.timeShift)
            + ((n : ℝ) * (P.freeFlowSpeed * P.timeShift) - P.jamSpacing) :=
          hb ⟨_, ⟨n, rfl⟩, rfl⟩
        refine le_min (min_le_left _ _) ?_
        rw [h1, ← min_add_add_right]
        refine le_min ?_ ?_
        · refine (min_le_right _ _).trans (le_of_eq ?_)
          push_cast
          ring
        · refine (min_le_left _ _).trans ?_
          linarith
    obtain ⟨x₀, hx₀⟩ := hx
    have hpos : 0 < P.freeFlowSpeed * P.timeShift := mul_pos P.freeFlowSpeed_pos P.timeShift_pos
    obtain ⟨n, hn⟩ := exists_nat_ge ((b - x₀) / (P.freeFlowSpeed * P.timeShift))
    have hn' : b ≤ x.position (t - (n : ℝ) * P.timeShift)
        + (n : ℝ) * (P.freeFlowSpeed * P.timeShift) := by
      have h2 := (div_le_iff₀ hpos).mp hn
      linarith [hx₀ (t - (n : ℝ) * P.timeShift)]
    exact (le_min le_rfl hn').trans (key n)

/-- The position of the last vehicle of a platoon is the least of the positions allowed by the
sums of the displacements of its drivers. A sum does not depend on the order of its terms. -/
theorem Newell.IsPlatoon.isGLB : ∀ {drivers : List Newell} {leader last : Trajectory},
    Newell.IsPlatoon drivers leader last → last.HasStart → ∀ t,
    IsGLB ((fun w : ℝ × ℝ => leader.position (t - w.1) + w.2) '' (drivers.map Newell.shifts).sum)
      (last.position t)
  | [], leader, last, h, _, t => by
    have h' : last = leader := h
    subst h'
    simp
  | P :: Ps, leader, last, h, hlast, t => by
    obtain ⟨x, hx, hPs⟩ := h
    have ih := fun t => Newell.IsPlatoon.isGLB hPs hlast t
    have hxs : x.HasStart := by
      obtain ⟨_, ⟨w, hw, _⟩⟩ := (ih t).nonempty
      obtain ⟨x₀, hx₀⟩ := hlast
      refine ⟨x₀ - w.2, fun s => ?_⟩
      have h1 : last.position (s + w.1) ≤ x.position (s + w.1 - w.1) + w.2 :=
        (ih (s + w.1)).1 ⟨w, hw, rfl⟩
      rw [add_sub_cancel_right] at h1
      linarith [hx₀ (s + w.1)]
    have h1 := fun t => hx.isGLB hxs t
    rw [List.map_cons, List.sum_cons]
    constructor
    · rintro _ ⟨_, ⟨w₁, hw₁, w₂, hw₂, rfl⟩, rfl⟩
      have a1 : last.position t ≤ x.position (t - w₂.1) + w₂.2 := (ih t).1 ⟨w₂, hw₂, rfl⟩
      have a2 : x.position (t - w₂.1) ≤ leader.position (t - w₂.1 - w₁.1) + w₁.2 :=
        (h1 (t - w₂.1)).1 ⟨w₁, hw₁, rfl⟩
      show last.position t ≤ leader.position (t - (w₁.1 + w₂.1)) + (w₁.2 + w₂.2)
      have e : t - (w₁.1 + w₂.1) = t - w₂.1 - w₁.1 := by ring
      rw [e]
      linarith
    · intro b hb
      refine (ih t).2 ?_
      rintro _ ⟨w₂, hw₂, rfl⟩
      have a3 : b - w₂.2 ≤ x.position (t - w₂.1) := by
        refine (h1 (t - w₂.1)).2 ?_
        rintro _ ⟨w₁, hw₁, rfl⟩
        have a4 : b ≤ leader.position (t - (w₁.1 + w₂.1)) + (w₁.2 + w₂.2) :=
          hb ⟨w₁ + w₂, ⟨w₁, hw₁, w₂, hw₂, rfl⟩, rfl⟩
        have e : t - (w₁.1 + w₂.1) = t - w₂.1 - w₁.1 := by ring
        rw [e] at a4
        show b - w₂.2 ≤ leader.position (t - w₂.1 - w₁.1) + w₁.2
        linarith
      show b ≤ x.position (t - w₂.1) + w₂.2
      linarith

/-- **The order of the drivers in a platoon makes no difference to the traffic behind it.** The
same drivers behind the same leader, in any two orders, give the last vehicle the same trajectory,
however much they differ in desired speed, time displacement and jam spacing. A truck at the head
of a platoon holds up the cars behind it, and a truck at the tail lets them run ahead; the traffic
behind the platoon sees the same in both cases.

The library asks Newell's rule at every time, so a platoon whose trips start somewhere is one that
comes out of a standing queue, such as the queue at a signal. -/
theorem Newell.IsPlatoon.order_irrelevant {drivers drivers' : List Newell}
    (hperm : drivers.Perm drivers') {leader last last' : Trajectory}
    (h : Newell.IsPlatoon drivers leader last) (h' : Newell.IsPlatoon drivers' leader last')
    (hs : last.HasStart) (hs' : last'.HasStart) (t : ℝ) :
    last.position t = last'.position t := by
  have e : (drivers.map Newell.shifts).sum = (drivers'.map Newell.shifts).sum :=
    (hperm.map _).sum_eq
  have h1 := h.isGLB hs t
  rw [e] at h1
  exact h1.unique (h'.isGLB hs' t)

/-- The case of two drivers. Let `a` follow the leader and `b` follow `a`, with the driver `P`
ahead of the driver `Q`. Let `c` follow the same leader and `e` follow `c`, with `Q` ahead of `P`.
The second vehicle has the same trajectory in both cases. -/
theorem Newell.swap_two_drivers (P Q : Newell) {leader a b c e : Trajectory}
    (ha : P.IsFollower a leader) (hb : Q.IsFollower b a)
    (hc : Q.IsFollower c leader) (he : P.IsFollower e c)
    (hbs : b.HasStart) (hes : e.HasStart) (t : ℝ) : b.position t = e.position t :=
  Newell.IsPlatoon.order_irrelevant (List.Perm.swap Q P [])
    (⟨a, ha, b, hb, rfl⟩ : Newell.IsPlatoon [P, Q] leader b)
    (⟨c, hc, e, he, rfl⟩ : Newell.IsPlatoon [Q, P] leader e) hbs hes t

/-- Behind every leader whose trip starts somewhere, every driver has a trajectory that obeys
Newell's rule and starts somewhere. -/
theorem Newell.exists_isFollower (P : Newell) (leader : Trajectory) (hL : leader.HasStart) :
    ∃ x : Trajectory, P.IsFollower x leader ∧ x.HasStart := by
  obtain ⟨x₀, hx₀⟩ := hL
  have hpos : 0 < P.freeFlowSpeed * P.timeShift := mul_pos P.freeFlowSpeed_pos P.timeShift_pos
  let g : ℝ → ℕ → ℝ := fun t m => leader.position (t - ((m : ℝ) + 1) * P.timeShift)
    + ((m : ℝ) * (P.freeFlowSpeed * P.timeShift) - P.jamSpacing)
  have hlow : ∀ t m, x₀ - P.jamSpacing ≤ g t m := by
    intro t m
    have h1 := hx₀ (t - ((m : ℝ) + 1) * P.timeShift)
    have h2 : 0 ≤ (m : ℝ) * (P.freeFlowSpeed * P.timeShift) := by positivity
    show x₀ - P.jamSpacing ≤ leader.position (t - ((m : ℝ) + 1) * P.timeShift)
      + ((m : ℝ) * (P.freeFlowSpeed * P.timeShift) - P.jamSpacing)
    linarith
  have hbdd : ∀ t, BddBelow (Set.range (g t)) := fun t =>
    ⟨x₀ - P.jamSpacing, by rintro _ ⟨m, rfl⟩; exact hlow t m⟩
  have hstep : ∀ t m, g (t + P.timeShift) (m + 1) = g t m + P.freeFlowSpeed * P.timeShift := by
    intro t m
    show leader.position (t + P.timeShift - (((m + 1 : ℕ) : ℝ) + 1) * P.timeShift)
        + (((m + 1 : ℕ) : ℝ) * (P.freeFlowSpeed * P.timeShift) - P.jamSpacing)
      = leader.position (t - ((m : ℝ) + 1) * P.timeShift)
        + ((m : ℝ) * (P.freeFlowSpeed * P.timeShift) - P.jamSpacing)
        + P.freeFlowSpeed * P.timeShift
    have e : t + P.timeShift - (((m + 1 : ℕ) : ℝ) + 1) * P.timeShift
        = t - ((m : ℝ) + 1) * P.timeShift := by push_cast; ring
    rw [e]
    push_cast
    ring
  have hzero : ∀ t, g (t + P.timeShift) 0 = leader.position t - P.jamSpacing := by
    intro t
    show leader.position (t + P.timeShift - (((0 : ℕ) : ℝ) + 1) * P.timeShift)
        + (((0 : ℕ) : ℝ) * (P.freeFlowSpeed * P.timeShift) - P.jamSpacing)
      = leader.position t - P.jamSpacing
    have e : t + P.timeShift - (((0 : ℕ) : ℝ) + 1) * P.timeShift = t := by push_cast; ring
    rw [e]
    push_cast
    ring
  refine ⟨⟨fun t => ⨅ m, g t m, ?_⟩, ?_, x₀ - P.jamSpacing, fun t => le_ciInf (hlow t)⟩
  · intro s t hst
    refine ciInf_mono (hbdd s) fun m => ?_
    have h1 := leader.position_monotone
      (show s - ((m : ℝ) + 1) * P.timeShift ≤ t - ((m : ℝ) + 1) * P.timeShift by linarith)
    show leader.position (s - ((m : ℝ) + 1) * P.timeShift) + _
      ≤ leader.position (t - ((m : ℝ) + 1) * P.timeShift) + _
    linarith
  · intro t
    show (⨅ m, g (t + P.timeShift) m)
      = min ((⨅ m, g t m) + P.freeFlowSpeed * P.timeShift) (leader.position t - P.jamSpacing)
    apply le_antisymm
    · apply le_min
      · rw [← sub_le_iff_le_add]
        refine le_ciInf fun m => ?_
        rw [sub_le_iff_le_add, ← hstep]
        exact ciInf_le (hbdd _) (m + 1)
      · rw [← hzero]
        exact ciInf_le (hbdd _) 0
    · refine le_ciInf fun m => ?_
      cases m with
      | zero => rw [hzero]; exact min_le_right _ _
      | succ m =>
        rw [hstep]
        exact (min_le_left _ _).trans (by linarith [ciInf_le (hbdd t) m])

/-- The theorem is not empty: behind every leader whose trip starts somewhere, the drivers of any
list form a platoon, and the trip of its last vehicle starts somewhere. -/
theorem Newell.exists_isPlatoon (drivers : List Newell) : ∀ leader : Trajectory,
    leader.HasStart → ∃ last, Newell.IsPlatoon drivers leader last ∧ last.HasStart := by
  induction drivers with
  | nil => exact fun leader h => ⟨leader, rfl, h⟩
  | cons P Ps ih =>
    intro leader h
    obtain ⟨x, hx, hxs⟩ := P.exists_isFollower leader h
    obtain ⟨last, hl, hls⟩ := ih x hxs
    exact ⟨last, ⟨x, hx, hl⟩, hls⟩

/-- A condition on the past is needed. Behind a leader who always stands still, the same driver
can always have stood in the queue, or can have driven up to it from far away at the desired
speed. Both trajectories obey Newell's rule at every time, and they differ. -/
theorem Newell.exists_two_followers : ∃ (P : Newell) (leader x y : Trajectory),
    P.IsFollower x leader ∧ P.IsFollower y leader ∧ x.position (-10) ≠ y.position (-10) := by
  refine ⟨⟨2, 1, 1, by norm_num, by norm_num, by norm_num⟩, ⟨fun _ => 0, fun _ _ _ => le_rfl⟩,
    ⟨fun _ => -1, fun _ _ _ => le_rfl⟩, ⟨fun t => min (2 * t) (-1), fun a b h => ?_⟩, ?_, ?_, ?_⟩
  · exact min_le_min (by linarith) le_rfl
  · intro t
    show (-1 : ℝ) = min (-1 + 2 * 1) (0 - 1)
    norm_num
  · intro t
    show min (2 * (t + 1)) (-1) = min (min (2 * t) (-1) + 2 * 1) (0 - 1)
    rw [← min_add_add_right, min_assoc, min_eq_right (show (0 : ℝ) - 1 ≤ -1 + 2 * 1 by norm_num)]
    congr 1 <;> ring
  · show (-1 : ℝ) ≠ min (2 * (-10)) (-1)
    norm_num

end FormalTraffic
