# Partial difference sets

Checker and data for [GSI-R-0021](https://generalised.si/research/partial-difference-sets-frobenius-groups):
27 of the group and parameter pairs that Nelson and Swartz leave open have no regular partial
difference set, and 4 have one.

A regular (v, k, λ, μ) partial difference set (PDS) in a group G of order v is a k-subset D with
D = D⁻¹, e ∉ D and DD⁻¹ = k·e + λD + μ(G − D − e); equivalently Cay(G, D) is a strongly regular
graph. Appendix C of Nelson and Swartz ([arXiv:2507.23039](https://arxiv.org/abs/2507.23039),
version 3 of 3 June 2026) lists 94 pairs of parameters and group, SmallGroup(v, id), as open. For 27
of them G has no regular PDS; the paper lists each with its parameters and group. For
(505, 120, 39, 25) in C₁₀₁ ⋊ C₅, (755, 174, 53, 36) in C₁₅₁ ⋊ C₅ and (273, 102, 41, 36) in both
groups C₉₁ ⋊ C₃ it has one. GSI's discovery engine decided all 31.

| Path | What it checks | Command | Time |
|---|---|---|---|
| `checks/gsi-r-0021/check.py` | the digests; the four constructions, five sets, at every element of the group; the base blocks in ℤ/101; the two groups C₉₁ ⋊ C₃ and the designs S(2,6,91) of Mills and McCalla; the arithmetic of the 27 case and group pairs; the A₀ stage with exact tests and parity certificates; controls | `python3 check.py` | 33 s |

## The checker

`check.py` needs only the Python 3 standard library, exits with status 0 if every check passes and
verifies the digests in `SHA256SUMS`. It reads `data/constructions.json` (the 5 sets D), `data/classes.json` (the admissible A₀ classes up
to multipliers for 20 cases, with the prime q and exponent c of each parity certificate) and
`data/pratt.json` (primality certificates for 4 primes above 3.3·10²⁴). The output is in
`check.out`. Run the command in the folder of the file. The time is wall-clock on one macOS machine
with Python 3.15.0. A pass verifies the finite statements for the data in the files; class counts
are counts of A₀ up to multipliers, not of PDS.

## Not covered

- No one outside the lab has reviewed the result. The four statements of the argument that the
  exclusions rest on (listed in the paper under The result) are proved in outline only, and the
  program does not prove them.
- 18 of the 27 exclusions need a step outside the published files: the whole argument for 7
  (125/4, 136/12 twice, 160/199, 273/3, 273/4, 755/1), the last stage for 5, and the completeness
  of a list for 6. For 381/1 one of the 51 classes excluded by parity has its prime outside the
  files. The group identifiers v/id are `SmallGroup(v, id)` from GAP runs in the lab, which the
  files do not reproduce; the checker identifies a group by (p, m, f).
- The range test is in double precision with tolerance 10⁻⁹. The 4 largest primes are proved by
  Pratt certificates. No result depends on an uncertified class group.
- An exclusion removes a Cayley graph on that group, not the strongly regular graph.
- Prior art was searched on 6 December 2026. No row-level history of Brouwer's table is available,
  so an unsourced entry there could have been missed.
- The discovery engine that found these results is not published.
- Lean 4 proofs are in preparation.

## Citation

Kishan Kumar, Regular partial difference sets in Frobenius groups, GSI-R-0021, https://generalised.si/research/partial-difference-sets-frobenius-groups, 2026.

## License

Apache License 2.0.
