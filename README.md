# FormalTraffic

Formalizing the fundamentals of traffic flow theory in Lean 4.

FormalTraffic is a library of traffic flow theory written in the [Lean 4](https://lean-lang.org)
proof assistant. It states the concepts of the theory as definitions and its results as theorems,
and Lean checks every proof. It is meant to be corrected and extended by the community.

The library is described in the paper [arXiv:2612.25641](https://arxiv.org/abs/2612.25641).

## What the library holds

| Layer | What it holds |
|-------|---------------|
| Traffic states | density, flow, mean speed, spacing, gap, headway |
| Conservation | cumulative count, conservation equation, shock speed |
| Measurement | Edie's flow, density and speed; time-mean and space-mean speeds |
| Fundamental diagram | capacity, critical density, regimes, wave speed, demand, supply |
| Specific diagrams | Greenshields' diagram, triangular diagram |
| Kinematic wave model | the LWR model, for smooth traffic and for traffic with shocks |
| Car following | trajectories, Newell's car-following rule |
| Queueing | arrival and departure curves, delay, point queue |
| Cell transmission model | cell grid, flow between cells, cell update |

The library covers deterministic traffic on a single homogeneous road, and a queue at a bottleneck.

## Getting started

1. [Install Lean 4](https://lean-lang.org/install/).
2. Download this repository and open a terminal in its folder.
3. Run:

   ```
   lake exe cache get
   lake build
   ```

The library is checked when the last line begins with `Build completed successfully`. Allow about
12 GB of disk space, most of it for the mathematical library
[Mathlib](https://github.com/leanprover-community/mathlib4).

To use the library in a Lean file, start the file with:

```lean
import FormalTraffic.Theorems
open FormalTraffic
```

## The files

| File | What it holds |
|------|---------------|
| [FormalTraffic.lean](FormalTraffic.lean) | The definitions, and the list of sources |
| [FormalTraffic/Theorems.lean](FormalTraffic/Theorems.lean) | The theorems |
| [examples/](examples) | Two short examples that use the library |

## Contributing

You can correct a definition, prove a new theorem, add a concept, or add a new layer, such as
networks or stochastic traffic. To report a mistake, open an issue.
See [CONTRIBUTING.md](CONTRIBUTING.md).

## What Lean does not check

Lean checks the proofs. It does not check that a definition says what the literature means, or that
a theorem describes real traffic. That is for traffic researchers to judge, so please read a
definition and its description before you rely on it.

## Citing

If you use the library, please cite the paper:

```bibtex
@misc{kontar2026formaltraffic,
  author = {Kontar, Wissam},
  title  = {{FormalTraffic}: Formalizing the Fundamentals of Traffic Flow Theory},
  year   = {2026},
  eprint = {2612.25641},
  archivePrefix = {arXiv},
  primaryClass  = {cs.AI},
  url    = {https://arxiv.org/abs/2612.25641}
}
```

## License

Released under the [Apache 2.0 license](LICENSE).