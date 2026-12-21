# The construction of the number systems, in Agda

A formalization in [Agda](https://github.com/agda/agda) of the content of
_A Construção dos Números_ (Jamil Ferreira, Textos Universitários, SBM),
following its table of contents: from Peano's axioms to the complex numbers
and the quaternions. There is one module per chapter.

| Module             | Chapter           | Main results                                                                                                                                                                                                                                               |
| ------------------ | ----------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `Ch1Preliminaries` | 1 Preliminaries   | equivalence relations and classes, setoids, partitions ↔ equivalence relations, compatible functions                                                                                                                                                       |
| `Ch2Naturals`      | 2 Natural numbers | Peano systems, the recursion theorem, arithmetic and order, pigeonhole principle, ℕ infinite (Dedekind), strong induction, well-ordering                                                                                                                   |
| `Ch3Integers`      | 3 Integers        | ℤ = (ℕ × ℕ)/∼, commutative ring without zero divisors, total order, ℤ and ℕ × ℕ countable, Cantor's theorem                                                                                                                                                |
| `Ch4Rationals`     | 4 Rationals       | ℚ = fractions/∼, field laws, inverse, order, density, Archimedean property, ℚ countable, ordered fields                                                                                                                                                    |
| `Ch5Reals`         | 5 Real numbers    | Dedekind cuts, ℝ is an ordered field, completeness (supremum), Archimedean property, √2 irrational but real, decimal expansions, ℝ uncountable, the Continuum Hypothesis (statement)                                                                       |
| `Ch6Complex`       | 6 Complex numbers | ℂ over any ordered field is a field with i² = −1, ℂ is not orderable, algebraic numbers are countable and transcendental reals exist, real quaternions are not commutative                                                                                 |
| `CauchyReals`      | beyond the book   | constructive reals as Bishop-regular Cauchy sequences (`--safe`): equality, order with apartness and cotransitivity, ring laws, inverses of reals apart from 0, completeness (every Cauchy sequence with modulus converges), density, Archimedean property |
| `CauchyDedekind`   | beyond the book   | Cauchy reals → Dedekind cuts (constructive, injective, preserves order and +); the inverse map with excluded middle; the two constructions are isomorphic                                                                                                  |
| `Classical`        | (none)            | the law of excluded middle (the only postulate)                                                                                                                                                                                                            |

## Logic

Chapters 1–4 and `CauchyReals` are checked with `--safe` (no postulates). The law of excluded
middle is postulated once, in `Classical`, and used from Chapter 5 on: for
the totality of the order of ℝ, suprema (where it also serves as
propositional resizing), decimal digits, the diagonal argument and the
existence of roots in Section 6.3. Quotients are represented as setoids.

`Ch5Reals` and `CauchyDedekind` use `--lossy-unification` (a sound option) for performance; see
the header of the file.

## Checking

With [Nix](https://nixos.org) (flakes enabled):

```bash
nix flake check          # type-checks src/Everything.agda in a sandbox
nix develop              # shell with Agda 2.7.0.1 + standard-library 2.2
```

Without Nix, install Agda 2.7.0.1 and the standard library 2.2, and run

```bash
agda +RTS -M8G -RTS src/Everything.agda
```

A full check from scratch takes about a minute and a half.
