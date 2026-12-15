import Mathlib

/-!
# Traffic flow theory: definitions

The concepts of traffic flow theory, as definitions only. Theorems about them are in
`FormalTraffic/Theorems.lean`.

1. Traffic states: density, flow, mean speed, spacing, gap and headway.
2. Conservation of vehicles: cumulative counts with their flow and density, the conservation
   equation, and the speed of the interface between two traffic states.
3. Measurement: Edie's generalized definitions over a region of the time–space plane, and the
   time-mean and space-mean speeds of vehicles observed at a point.
4. The fundamental diagram and the quantities derived from it.
5. Specific fundamental diagrams: Greenshields and triangular.
6. The kinematic wave (LWR) model.
7. Vehicle trajectories and Newell's car-following model.
8. Queueing at a bottleneck: arrival and departure curves, delay, the point queue.
9. The cell transmission model: the flow between two sections, and one time step on a road of
   cells.

Quantities are real numbers. Units are a convention (for example km, h, veh) and are not checked.

Three conventions of Lean matter here. Division by zero returns `0`. The derivative of a
function at a point where it has none is `0`. The least upper bound of a set of numbers that is
empty or has no upper bound is `0`, and so is the greatest lower bound of a set that is empty or
has no lower bound. The descriptions say where a definition meets one of them.

## Sources

The descriptions name their sources by author and title. The full references are:

- Daganzo (1994). The cell transmission model: a dynamic representation of highway traffic
  consistent with the hydrodynamic theory. Transportation Research Part B 28(4), 269–287.
- Daganzo (1995). The cell transmission model, part II: network traffic. Transportation Research
  Part B 29(2), 79–93.
- Daganzo (2005). A variational formulation of kinematic waves: basic theory and complex boundary
  conditions. Transportation Research Part B 39(2), 187–196.
- Edie (1963). Discussion of traffic stream measurements and definitions. Proceedings of the
  Second International Symposium on the Theory of Traffic Flow (London, 1963), OECD, Paris, 1965,
  139–154.
- Greenshields (1935). A study of traffic capacity. Highway Research Board Proceedings 14,
  448–477.
- Lebacque (1996). The Godunov scheme and what it means for first order traffic flow models.
  Proceedings of the 13th International Symposium on Transportation and Traffic Theory, Lyon,
  647–677.
- Lighthill and Whitham (1955). On kinematic waves II. A theory of traffic flow on long crowded
  roads. Proceedings of the Royal Society of London, Series A 229(1178), 317–345.
- Newell (1982). Applications of Queueing Theory, second edition. Chapman and Hall, London.
- Newell (1993). A simplified theory of kinematic waves in highway traffic. Part I: general
  theory. Part II: queueing at freeway bottlenecks. Part III: multi-destination flows.
  Transportation Research Part B 27(4), 281–313.
- Newell (2002). A simplified car-following theory: a lower order model. Transportation Research
  Part B 36(3), 195–205.
- Richards (1956). Shock waves on the highway. Operations Research 4(1), 42–51.
- Vickrey (1969). Congestion theory and transport investment. American Economic Review 59(2),
  251–260.
- Wardrop (1952). Some theoretical aspects of road traffic research. Proceedings of the
  Institution of Civil Engineers 1(3), 325–362.
-/

namespace FormalTraffic

/-! ## 1. Traffic states -/

/-- A traffic state: a traffic stream described by its density `k` (vehicles per unit length) and
its flow `q` (vehicles per unit time). Both are nonnegative, and an empty road carries no flow. -/
structure TrafficState where
  density : ℝ
  flow : ℝ
  density_nonneg : 0 ≤ density
  flow_nonneg : 0 ≤ flow
  flow_eq_zero_of_density_eq_zero : density = 0 → flow = 0

/-- The mean speed `v = q / k` of a traffic state, which is the space-mean speed. An empty road
has no mean speed, and Lean returns `0` there.

Source: J. G. Wardrop, "Some theoretical aspects of road traffic research". -/
noncomputable def TrafficState.speed (s : TrafficState) : ℝ :=
  s.flow / s.density

/-- The mean spacing `s = 1 / k` of a traffic state: the average distance from the front of one
vehicle to the front of the next, within one lane when `k` is the density of that lane. It
includes the length of one vehicle. An empty road has no spacing, and Lean returns `0` there. -/
noncomputable def TrafficState.spacing (s : TrafficState) : ℝ :=
  1 / s.density

/-- The mean gap `g = s − ℓ` of a traffic state with mean spacing `s`, for vehicles of mean length
`ℓ`: the average empty distance from the rear of one vehicle to the front of the next. It has this
meaning for `ℓ > 0` and `0 < k ≤ 1 / ℓ`. -/
noncomputable def TrafficState.gap (s : TrafficState) (vehicleLength : ℝ) : ℝ :=
  s.spacing - vehicleLength

/-- The mean headway `h = 1 / q` of a traffic state: the average time between successive vehicles
at a fixed point, within one lane when `q` is the flow of that lane. Without flow there is no
finite headway, and Lean returns `0`. -/
noncomputable def TrafficState.headway (s : TrafficState) : ℝ :=
  1 / s.flow

/-! ## 2. Conservation of vehicles -/

/-- A cumulative count `N(x, t)`: the number of vehicles that have passed location `x` by time
`t`, counted from a reference vehicle. It does not decrease with time, and it does not increase
with distance along the road.

The count is meant as a continuous curve, as for a fluid. A count of whole vehicles is a
staircase, whose flow and density in the sense below are `0`.

Sources: G. F. Newell, "A simplified theory of kinematic waves in highway traffic"; C. F. Daganzo,
"A variational formulation of kinematic waves: basic theory and complex boundary conditions". -/
structure CumulativeCount where
  count : ℝ → ℝ → ℝ
  count_monotone_in_time : ∀ x, Monotone (fun t => count x t)
  count_antitone_in_space : ∀ t, Antitone (fun x => count x t)

/-- The flow at a point of the time–space plane, `q = ∂N/∂t`. Where the count has no derivative in
time, Lean returns `0`. -/
noncomputable def CumulativeCount.flow (N : CumulativeCount) (x t : ℝ) : ℝ :=
  deriv (fun τ => N.count x τ) t

/-- The density at a point of the time–space plane, `k = −∂N/∂x`. Where the count has no
derivative in space, Lean returns `0`. -/
noncomputable def CumulativeCount.density (N : CumulativeCount) (x t : ℝ) : ℝ :=
  -deriv (fun ξ => N.count ξ t) x

/-- Conservation of vehicles for a density `k(x, t)` and a flow `q(x, t)` on a road without
entrances or exits: `∂k/∂t + ∂q/∂x = 0`.

This is conservation for smooth traffic, so both derivatives must exist at every point. Across a
shock, conservation is the condition of `shockSpeed_eq_iff`.

Source: M. J. Lighthill and G. B. Whitham, "On kinematic waves II. A theory of traffic flow on long
crowded roads". -/
def ConservesVehicles (k q : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, DifferentiableAt ℝ (fun τ => k x τ) t ∧ DifferentiableAt ℝ (fun ξ => q ξ t) x ∧
    deriv (fun τ => k x τ) t + deriv (fun ξ => q ξ t) x = 0

/-- The shock speed between an upstream state `(k_u, q_u)` and a downstream state `(k_d, q_d)`:
`(q_d − q_u) / (k_d − k_u)`. It follows from conservation of vehicles across the interface between
the two states.

The formula does not say that the interface lasts. When a signal turns green, for example, the
interface at the head of the queue can spread into states of intermediate density. Two states of
equal density have no shock, and Lean returns `0` for them.

Source: M. J. Lighthill and G. B. Whitham, "On kinematic waves II. A theory of traffic flow on
long crowded roads". -/
noncomputable def shockSpeed (upstream downstream : TrafficState) : ℝ :=
  (downstream.flow - upstream.flow) / (downstream.density - upstream.density)

/-! ## 3. Measurement -/

/-- Traffic observed over a region of the time–space plane: the area of the region (length ×
time), the total distance traveled in it by all vehicles, and the total time that they spent in
it. The three numbers are given. They are not computed from trajectories.

Source: L. C. Edie, "Discussion of traffic stream measurements and definitions". -/
structure TimeSpaceRegion where
  area : ℝ
  distanceTravelled : ℝ
  timeSpent : ℝ
  area_pos : 0 < area
  distanceTravelled_nonneg : 0 ≤ distanceTravelled
  timeSpent_nonneg : 0 ≤ timeSpent
  distanceTravelled_eq_zero_of_timeSpent_eq_zero : timeSpent = 0 → distanceTravelled = 0

/-- Edie's flow: the distance traveled in the region divided by its area. -/
noncomputable def TimeSpaceRegion.flow (R : TimeSpaceRegion) : ℝ :=
  R.distanceTravelled / R.area

/-- Edie's density: the time spent in the region divided by its area. -/
noncomputable def TimeSpaceRegion.density (R : TimeSpaceRegion) : ℝ :=
  R.timeSpent / R.area

/-- Edie's speed: the distance traveled in the region divided by the time spent in it. If no
vehicle was in the region there is no speed, and Lean returns `0`. -/
noncomputable def TimeSpaceRegion.speed (R : TimeSpaceRegion) : ℝ :=
  R.distanceTravelled / R.timeSpent

/-- The traffic state measured over a time–space region. -/
noncomputable def TimeSpaceRegion.state (R : TimeSpaceRegion) : TrafficState where
  density := R.density
  flow := R.flow
  density_nonneg := div_nonneg R.timeSpent_nonneg R.area_pos.le
  flow_nonneg := div_nonneg R.distanceTravelled_nonneg R.area_pos.le
  flow_eq_zero_of_density_eq_zero := by
    intro h
    have ht : R.timeSpent = 0 := by
      simpa [TimeSpaceRegion.density, R.area_pos.ne'] using h
    simp [TimeSpaceRegion.flow, R.distanceTravelled_eq_zero_of_timeSpent_eq_zero ht]

/-- The time-mean speed of `n` vehicles that pass a fixed point with speeds `v i`: the arithmetic
mean of the speeds. With no vehicle observed, Lean returns `0`.

Source: J. G. Wardrop, "Some theoretical aspects of road traffic research". -/
noncomputable def timeMeanSpeed {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  (∑ i, v i) / n

/-- The space-mean speed obtained from the speeds `v i` of `n` vehicles that pass a fixed point:
the harmonic mean of the speeds. In stationary, homogeneous traffic it is the mean speed of the
vehicles on a stretch of road at one instant, and the speed that satisfies `q = k v`.

The speeds must be positive, since a stopped vehicle never passes the point. With no vehicle
observed, Lean returns `0`.

Source: J. G. Wardrop, "Some theoretical aspects of road traffic research". -/
noncomputable def spaceMeanSpeed {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  n / ∑ i, 1 / v i

/-! ## 4. The fundamental diagram -/

/-- The fundamental diagram of a road: the relation `q = Q(k)` between flow and density in
stationary, homogeneous traffic. It is an empirical relation that describes how drivers behave on
average.

The diagram is given by its flow `Q` and its jam density `k_j`. The flow is nonnegative and
bounded between `0` and `k_j`, and it is zero on an empty road and at the jam density.

The diagram need not be continuous or concave. A result that needs one of these properties assumes
it (`IsContinuous`, `IsConcave`). The demand, the supply, the flow between cells and the kinematic
wave model are meant for a concave diagram, and not for one with a capacity drop.

Sources: B. D. Greenshields, "A study of traffic capacity"; M. J. Lighthill and G. B. Whitham, "On
kinematic waves II. A theory of traffic flow on long crowded roads". -/
structure FundamentalDiagram where
  flow : ℝ → ℝ
  jamDensity : ℝ
  jamDensity_pos : 0 < jamDensity
  flow_nonneg : ∀ k, 0 ≤ k → k ≤ jamDensity → 0 ≤ flow k
  flow_zero : flow 0 = 0
  flow_jamDensity : flow jamDensity = 0
  flow_bounded : ∃ M, ∀ k, 0 ≤ k → k ≤ jamDensity → flow k ≤ M

/-- The capacity `q_max`: the least upper bound of the flow over the densities from `0` to `k_j`.
For a continuous diagram this is the maximum flow. -/
noncomputable def FundamentalDiagram.capacity (F : FundamentalDiagram) : ℝ :=
  sSup (F.flow '' Set.Icc 0 F.jamDensity)

/-- The equilibrium speed `V(k) = Q(k) / k`: the speed of traffic of density `k` that obeys the
diagram. At `k = 0` Lean returns `0`. The speed on an empty road is `freeFlowSpeed`. -/
noncomputable def FundamentalDiagram.speed (F : FundamentalDiagram) (k : ℝ) : ℝ :=
  F.flow k / k

/-- The free-flow speed `v_f`: the slope of the diagram at zero density, which is the speed of a
vehicle on an otherwise empty road. If the diagram has no finite slope there, Lean returns `0`. -/
noncomputable def FundamentalDiagram.freeFlowSpeed (F : FundamentalDiagram) : ℝ :=
  derivWithin F.flow (Set.Ici 0) 0

/-- The kinematic wave speed `c(k) = Q′(k)`: the speed at which a small disturbance travels
through traffic of density `k`. Where the diagram has a kink or a jump, Lean returns `0`. At the
two ends, `k = 0` and `k = k_j`, the value also depends on how the flow is written outside the
diagram.

Source: M. J. Lighthill and G. B. Whitham, "On kinematic waves II. A theory of traffic flow on
long crowded roads". -/
noncomputable def FundamentalDiagram.waveSpeed (F : FundamentalDiagram) (k : ℝ) : ℝ :=
  deriv F.flow k

/-- A critical density `k_c`: a density at which the flow reaches the capacity. A triangular
diagram has one, a trapezoidal diagram has a range of them, and a diagram with a capacity drop may
have none. -/
def FundamentalDiagram.IsCriticalDensity (F : FundamentalDiagram) (k : ℝ) : Prop :=
  0 ≤ k ∧ k ≤ F.jamDensity ∧ F.flow k = F.capacity

/-- The free-flow regime: densities at or below a critical density. It is meant for a diagram with
one critical density, which belongs to both regimes. -/
def FundamentalDiagram.IsFreeFlow (F : FundamentalDiagram) (k : ℝ) : Prop :=
  ∃ kc, F.IsCriticalDensity kc ∧ 0 ≤ k ∧ k ≤ kc

/-- The congested regime: densities at or above a critical density. It is meant for a diagram with
one critical density, which belongs to both regimes. -/
def FundamentalDiagram.IsCongested (F : FundamentalDiagram) (k : ℝ) : Prop :=
  ∃ kc, F.IsCriticalDensity kc ∧ kc ≤ k ∧ k ≤ F.jamDensity

/-- A continuous diagram: the flow is continuous on the densities from `0` to `k_j`. -/
def FundamentalDiagram.IsContinuous (F : FundamentalDiagram) : Prop :=
  ContinuousOn F.flow (Set.Icc 0 F.jamDensity)

/-- A concave diagram, the usual assumption of kinematic wave theory. -/
def FundamentalDiagram.IsConcave (F : FundamentalDiagram) : Prop :=
  ConcaveOn ℝ (Set.Icc 0 F.jamDensity) F.flow

/-- The demand `D(k)`: the largest flow that traffic of density `k` can send downstream. It is the
least upper bound of the flow at densities from `0` to `k`. On a triangular diagram it is `Q(k)`
up to the critical density and `q_max` above it.

It is meant for a concave diagram and `0 ≤ k ≤ k_j`. On a diagram with a capacity drop it would
let a queue discharge at the full capacity.

Sources: J. P. Lebacque, "The Godunov scheme and what it means for first order traffic flow
models"; C. F. Daganzo, "The cell transmission model, part II: network traffic". -/
noncomputable def FundamentalDiagram.demand (F : FundamentalDiagram) (k : ℝ) : ℝ :=
  sSup (F.flow '' Set.Icc 0 k)

/-- The supply `S(k)`: the largest flow that a section of density `k` can receive from upstream.
It is the least upper bound of the flow at densities from `k` to `k_j`. On a triangular diagram it
is `q_max` up to the critical density and `Q(k)` above it. It is meant for a concave diagram and
`0 ≤ k ≤ k_j`.

Sources: J. P. Lebacque, "The Godunov scheme and what it means for first order traffic flow
models"; C. F. Daganzo, "The cell transmission model, part II: network traffic". -/
noncomputable def FundamentalDiagram.supply (F : FundamentalDiagram) (k : ℝ) : ℝ :=
  sSup (F.flow '' Set.Icc k F.jamDensity)

/-- An equilibrium state: a traffic state that lies on the fundamental diagram. This is a
hypothesis about behavior. A result proved under it holds only for traffic that obeys the diagram.
-/
def TrafficState.IsEquilibrium (s : TrafficState) (F : FundamentalDiagram) : Prop :=
  s.density ≤ F.jamDensity ∧ s.flow = F.flow s.density

/-! ## 5. Specific fundamental diagrams -/

/-- The parameters of Greenshields' model: the free-flow speed `v_f` and the jam density `k_j`,
both positive. Here `v_f` is the speed at which his straight line meets zero density.

Source: B. D. Greenshields, "A study of traffic capacity". -/
structure Greenshields where
  freeFlowSpeed : ℝ
  jamDensity : ℝ
  freeFlowSpeed_pos : 0 < freeFlowSpeed
  jamDensity_pos : 0 < jamDensity

/-- Greenshields' speed–density relation: the speed falls linearly with density, `V(k) = v_f (1 −
k / k_j)`, for `0 ≤ k ≤ k_j`. -/
noncomputable def Greenshields.speed (G : Greenshields) (k : ℝ) : ℝ :=
  G.freeFlowSpeed * (1 - k / G.jamDensity)

/-- The flow–density relation of Greenshields' model: the parabola `Q(k) = k V(k)`, for `0 ≤ k ≤
k_j`. -/
noncomputable def Greenshields.flow (G : Greenshields) (k : ℝ) : ℝ :=
  k * G.speed k

/-- The critical density of Greenshields' model: half the jam density. -/
noncomputable def Greenshields.criticalDensity (G : Greenshields) : ℝ :=
  G.jamDensity / 2

/-- The capacity of Greenshields' model: `v_f k_j / 4`. -/
noncomputable def Greenshields.capacity (G : Greenshields) : ℝ :=
  G.freeFlowSpeed * G.jamDensity / 4

/-- The parameters of the triangular fundamental diagram: the free-flow speed `v_f`, the backward
wave speed `w` and the jam density `k_j`, all positive.

Source: G. F. Newell, "A simplified theory of kinematic waves in highway traffic". -/
structure Triangular where
  freeFlowSpeed : ℝ
  waveSpeed : ℝ
  jamDensity : ℝ
  freeFlowSpeed_pos : 0 < freeFlowSpeed
  waveSpeed_pos : 0 < waveSpeed
  jamDensity_pos : 0 < jamDensity

/-- The triangular flow–density relation: the lower of the free-flow branch `v_f k` and the
congested branch `w (k_j − k)`, for `0 ≤ k ≤ k_j`. -/
noncomputable def Triangular.flow (T : Triangular) (k : ℝ) : ℝ :=
  min (T.freeFlowSpeed * k) (T.waveSpeed * (T.jamDensity - k))

/-- The critical density of the triangular diagram, where its two branches meet: `k_c = w k_j /
(v_f + w)`. -/
noncomputable def Triangular.criticalDensity (T : Triangular) : ℝ :=
  T.waveSpeed * T.jamDensity / (T.freeFlowSpeed + T.waveSpeed)

/-- The capacity of the triangular diagram: `q_max = v_f k_c`. -/
noncomputable def Triangular.capacity (T : Triangular) : ℝ :=
  T.freeFlowSpeed * T.criticalDensity

/-! ## 6. The kinematic wave model -/

/-- The kinematic wave (LWR) model for smooth traffic: at every point of the time–space plane the
flow is the equilibrium flow of the local density, `∂N/∂t = Q(−∂N/∂x)`.

Both derivatives must exist at every point and at all times, so a count with a shock does not
satisfy it. For traffic with shocks use `FundamentalDiagram.IsLWRSolution`.

Sources: M. J. Lighthill and G. B. Whitham, "On kinematic waves II. A theory of traffic flow on
long crowded roads"; P. I. Richards, "Shock waves on the highway". -/
def FundamentalDiagram.IsSmoothLWRSolution (F : FundamentalDiagram) (N : CumulativeCount) :
    Prop :=
  ∀ x t, DifferentiableAt ℝ (fun τ => N.count x τ) t ∧
    DifferentiableAt ℝ (fun ξ => N.count ξ t) x ∧
    N.density x t ≤ F.jamDensity ∧ N.flow x t = F.flow (N.density x t)

/-- The relative capacity `R(v) = sup_k (Q(k) − k v)`, over the densities from `0` to `k_j`: the
largest rate at which vehicles can pass an observer who moves at speed `v`. For a stationary
observer it is the capacity.

Source: C. F. Daganzo, "A variational formulation of kinematic waves: basic theory and complex
boundary conditions". -/
noncomputable def FundamentalDiagram.relativeCapacity (F : FundamentalDiagram) (v : ℝ) : ℝ :=
  sSup ((fun k => F.flow k - k * v) '' Set.Icc 0 F.jamDensity)

/-- The kinematic wave (LWR) model as a minimum principle, for a homogeneous road without
entrances, exits or bottlenecks.

An observer who travels in a straight line from `(y, s)` to `(x, t)`, at speed `v`, is passed by
at most `(t − s) R(v)` vehicles. So `N(x, t)` is at most `N(y, s) + (t − s) R(v)`. The model takes
`N(x, t)` as the least of these bounds over all starting points `y`. No derivative appears, so the
principle holds through shocks.

It is meant for a concave diagram whose slope is finite at zero density and at the jam density.

The principle is asked at all times, past and future. It does not cover a problem with given
initial data, such as a queue that discharges when a signal turns green.

Sources: G. F. Newell, "A simplified theory of kinematic waves in highway traffic"; C. F. Daganzo,
"A variational formulation of kinematic waves: basic theory and complex boundary conditions". -/
def FundamentalDiagram.IsLWRSolution (F : FundamentalDiagram) (N : CumulativeCount) : Prop :=
  ∀ x s t, s < t →
    IsLeast
      (Set.range fun y => N.count y s + (t - s) * F.relativeCapacity ((x - y) / (t - s)))
      (N.count x t)

/-! ## 7. Trajectories and car following -/

/-- A vehicle trajectory: the position of a fixed point of the vehicle, for example its front
bumper, as a function of time. Vehicles do not travel backward. The position need not be
continuous, and a result that needs continuity assumes it. -/
structure Trajectory where
  position : ℝ → ℝ
  position_monotone : Monotone position

/-- The speed of a vehicle at time `t`: the derivative of its position. Where the position has no
derivative, Lean returns `0`. -/
noncomputable def Trajectory.speed (X : Trajectory) (t : ℝ) : ℝ :=
  deriv X.position t

/-- The spacing between a vehicle and its leader at time `t`: the distance between the same point
on the two vehicles, for example front to front. -/
def Trajectory.spacing (follower leader : Trajectory) (t : ℝ) : ℝ :=
  leader.position t - follower.position t

/-- The gap between a vehicle and its leader at time `t`: the empty distance from the rear of the
leader to the front of the follower, for a leader of length `leaderLength`. Positions are those of
the front bumpers. -/
def Trajectory.gap (follower leader : Trajectory) (leaderLength : ℝ) (t : ℝ) : ℝ :=
  follower.spacing leader t - leaderLength

/-- The parameters of Newell's car-following model for one driver: the desired speed `v_f`, the
time displacement `τ` and the space displacement `d`, all positive. The displacement `d` is the
spacing at zero speed, so it is called `jamSpacing` here.

Source: G. F. Newell, "A simplified car-following theory: a lower order model". -/
structure Newell where
  freeFlowSpeed : ℝ
  timeShift : ℝ
  jamSpacing : ℝ
  freeFlowSpeed_pos : 0 < freeFlowSpeed
  timeShift_pos : 0 < timeShift
  jamSpacing_pos : 0 < jamSpacing

/-- Newell's car-following rule. In congested traffic, the trajectory of a vehicle is that of its
leader displaced by `τ` in time and `d` in space. Otherwise the vehicle travels at its desired
speed `v_f`. With `x_n` the position of the vehicle and `x_{n−1}` that of its leader, `x_n(t + τ)
= min {x_n(t) + v_f τ, x_{n−1}(t) − d}`.

The rule is asked at all times. The desired speed bounds the distance covered in each interval
`τ`, not the speed at each instant.

Source: G. F. Newell, "A simplified car-following theory: a lower order model". -/
def Newell.IsFollower (P : Newell) (follower leader : Trajectory) : Prop :=
  ∀ t, follower.position (t + P.timeShift) =
    min (follower.position t + P.freeFlowSpeed * P.timeShift) (leader.position t - P.jamSpacing)

/-- The equilibrium spacing of Newell's model at speed `v`: `s = d + τ v`, for `0 ≤ v ≤ v_f`. At
`v = v_f` it is the least spacing, since a driver in free flow may be farther behind. While the
speed changes, the spacing can differ from it.

Source: G. F. Newell, "A simplified car-following theory: a lower order model". -/
def Newell.equilibriumSpacing (P : Newell) (v : ℝ) : ℝ :=
  P.jamSpacing + P.timeShift * v

/-- The triangular fundamental diagram that corresponds to Newell's model for identical drivers,
with wave speed `w = d / τ` and jam density `k_j = 1 / d`.

Source: G. F. Newell, "A simplified car-following theory: a lower order model". -/
noncomputable def Newell.toTriangular (P : Newell) : Triangular where
  freeFlowSpeed := P.freeFlowSpeed
  waveSpeed := P.jamSpacing / P.timeShift
  jamDensity := 1 / P.jamSpacing
  freeFlowSpeed_pos := P.freeFlowSpeed_pos
  waveSpeed_pos := div_pos P.jamSpacing_pos P.timeShift_pos
  jamDensity_pos := one_div_pos.mpr P.jamSpacing_pos

/-! ## 8. Queueing at a bottleneck -/

/-- A queue at a bottleneck, described by two cumulative curves. `A(t)` is the number of vehicles
that would have reached the bottleneck by time `t` had there been no queue, and `D(t)` is the
number that have passed it. Both never decrease, and a vehicle cannot depart before it arrives.

Source: G. F. Newell, "Applications of Queueing Theory". -/
structure BottleneckQueue where
  arrivals : ℝ → ℝ
  departures : ℝ → ℝ
  arrivals_monotone : Monotone arrivals
  departures_monotone : Monotone departures
  departures_le_arrivals : ∀ t, departures t ≤ arrivals t

/-- The queue length at time `t`: the vertical distance `A(t) − D(t)` between the two curves. This
is the queue of a point queue. A queue with physical length holds more vehicles. -/
def BottleneckQueue.length (B : BottleneckQueue) (t : ℝ) : ℝ :=
  B.arrivals t - B.departures t

/-- The arrival rate at time `t`: the slope of the arrival curve. Where the curve has no slope,
Lean returns `0`. -/
noncomputable def BottleneckQueue.arrivalRate (B : BottleneckQueue) (t : ℝ) : ℝ :=
  deriv B.arrivals t

/-- The departure rate at time `t`: the slope of the departure curve. Where the curve has no
slope, Lean returns `0`. -/
noncomputable def BottleneckQueue.departureRate (B : BottleneckQueue) (t : ℝ) : ℝ :=
  deriv B.departures t

/-- The delay of the vehicle that arrives at time `t`, with vehicles served first in, first out:
the horizontal distance between the two curves. If the vehicle never departs, Lean returns `0`. -/
noncomputable def BottleneckQueue.delay (B : BottleneckQueue) (t : ℝ) : ℝ :=
  sInf {w | 0 ≤ w ∧ B.arrivals t ≤ B.departures (t + w)}

/-- The total delay between times `a ≤ b`: the area between the arrival and departure curves, in
vehicle-hours. -/
noncomputable def BottleneckQueue.totalDelay (B : BottleneckQueue) (a b : ℝ) : ℝ :=
  ∫ t in a..b, B.length t

/-- The point-queue model for a bottleneck of capacity `μ`: vehicles depart at rate `μ` while
there is a queue, and as they arrive otherwise. In terms of the curves, `D(t)` is the greatest
lower bound of `A(u) + μ (t − u)` over all `u ≤ t`.

Source: W. S. Vickrey, "Congestion theory and transport investment". -/
def BottleneckQueue.IsPointQueue (B : BottleneckQueue) (μ : ℝ) : Prop :=
  ∀ t, IsGLB ((fun u => B.arrivals u + μ * (t - u)) '' Set.Iic t) (B.departures t)

/-! ## 9. The cell transmission model -/

/-- The grid of the cell transmission model: a road divided into cells of length `Δx`, and time
divided into steps of duration `Δt`, both positive. A theorem that needs a relation between the
two, such as `Δx = v_f Δt`, states it.

Source: C. F. Daganzo, "The cell transmission model: a dynamic representation of highway traffic
consistent with the hydrodynamic theory". -/
structure CellGrid where
  cellLength : ℝ
  timeStep : ℝ
  cellLength_pos : 0 < cellLength
  timeStep_pos : 0 < timeStep

/-- The flow from an upstream section of density `kUp` to a downstream section of density `kDown`:
the smaller of what the first can send and what the second can receive, `min {D(kUp), S(kDown)}`.
Both sections have the same diagram, which is meant to be concave.

Sources: C. F. Daganzo, "The cell transmission model, part II: network traffic"; J. P. Lebacque,
"The Godunov scheme and what it means for first order traffic flow models". -/
noncomputable def FundamentalDiagram.boundaryFlow (F : FundamentalDiagram) (kUp kDown : ℝ) : ℝ :=
  min (F.demand kUp) (F.supply kDown)

/-- One time step of the cell transmission model on a homogeneous road without ends. With `y_i`
the flow from cell `i − 1` into cell `i`, the new density of cell `i` is `k_i + (Δt / Δx) (y_i −
y_{i+1})`.

It is meant for a concave diagram, and for cells that no wave crosses in less than one time step.
On shorter cells a density can become negative or exceed `k_j`.

Sources: C. F. Daganzo, "The cell transmission model: a dynamic representation of highway traffic
consistent with the hydrodynamic theory"; J. P. Lebacque, "The Godunov scheme and what it means
for first order traffic flow models". -/
noncomputable def FundamentalDiagram.cellStep (F : FundamentalDiagram) (G : CellGrid)
    (k : ℤ → ℝ) (i : ℤ) : ℝ :=
  k i + G.timeStep / G.cellLength *
    (F.boundaryFlow (k (i - 1)) (k i) - F.boundaryFlow (k i) (k (i + 1)))

end FormalTraffic
