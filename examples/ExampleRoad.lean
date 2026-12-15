import FormalTraffic.Theorems

/-! # An example road

A small file that uses the library. It is not part of the library.

A road is defined by its free-flow speed, wave speed and jam density, here in km/h and veh/km,
with three proofs that they are positive. Lean then treats the road as a triangular diagram, and
every theorem about triangular diagrams applies to it. -/

open FormalTraffic

/-- A road with free-flow speed `v_f = 100` km/h, wave speed `w = 20` km/h and jam density
`k_j = 150` veh/km. -/
noncomputable def exampleRoad : Triangular :=
  { freeFlowSpeed := 100, waveSpeed := 20, jamDensity := 150,
    freeFlowSpeed_pos := by norm_num, waveSpeed_pos := by norm_num, jamDensity_pos := by norm_num }

/-- The capacity of the example road is `2500` veh/h. -/
example : exampleRoad.toFundamentalDiagram.capacity = 2500 := by
  rw [exampleRoad.toFundamentalDiagram_capacity]
  norm_num [Triangular.capacity, Triangular.criticalDensity, exampleRoad]
