# Novelty check: Lean formalization of Paper III, Sections 3–4 (part)

Date: 2026-12-21. Method: keyword-only web searches (Lean 4, Mathlib, non-commutative rank, commutative
rank, compression spaces, matrix spaces). No statement of the paper was typed into a search.

- The results formalized here appear in the paper itself (Zenodo 10.5281/zenodo.25458155), which proves
  them by hand, except two results that the paper cites: the bound `M(4) ≤ 6` (from the earlier paper) and
  the classification of matrix spaces of rank at most 2 (its consequence used by the paper, for `crk = 2` and
  `ncrk = 3`, is proved here following the self-contained proof in the earlier paper):
  - the identities `R Pᵏ Q ≡ 0`;
  - the syzygies of `Alt₃`;
  - the recursion `H₁₂` and its closed form;
  - the bootstrap arithmetic of Theorem 1.2 (2)–(3);
  - Lemma 3.1 (2) in normal form and the normal form itself;
  - Lemma 4.1 (1)–(3) and Lemma 4.2, for matrix spaces over infinite fields;
  - Proposition 3.3 (`M(5) ≤ 7`), over infinite fields, from the classification of spaces of commutative
    rank at most 2, taken as a named input (`Alt3Classification`);
  - Lemma 3.4, over infinite fields, from the same named input;
  - Proposition 3.5 (`M(8) ≤ 13`, `M(12) ≤ 21`), over infinite fields, from the same named input and the bound
    `M(4) ≤ 6`;
  - the bound `M(4) ≤ 6`, which the paper takes from the earlier paper, over infinite fields, from the same named
    input;
  - the classification statement used by the paper (a matrix space with `crk = 2` and `ncrk = 3` is the full
    space `Alt₃` in a `3 × 3` block), over every infinite field, following the self-contained proof in the
    earlier paper; with it, the base cases of Theorem 1.2 (1), Lemma 3.4 and Theorem 1.2 (1)–(3) for matrix
    spaces hold over every infinite field with no named input;
  - the first assertion of Theorem 1.2 (2) and the bound `ncrk(L) ≤ 2r − ⌊(log₂ r)/3⌋ − 1 − 1_{r ≥ 7}` for
    matrix spaces over infinite fields, from the base cases of Theorem 1.2 (1);
  - Theorem 1.2 (3) (main display) for matrix spaces over infinite fields, from the same base cases, and its
    remaining statements (the form "every `r ≥ T_{K+4}`", `Δ(r)/log r → ∞` and the bound through `log₂*`), for
    an abstract `Δ` and, for matrix spaces over infinite fields, from the classification;
  - the five lower bounds on `δ_M` in Theorem 1.3 (2), for an abstract `M`.
- For the classification statement, our keyword searches (Lean, spaces of matrices of bounded rank,
  Atkinson–Lloyd) found no Lean formalization of the classification of matrix spaces of rank at most 2 or of
  the consequence used here. One search summary mentioned a formalized classification of singular subspaces of
  `3 × 3` complex matrices in a Lean tensor-network library; we could not confirm it, and the document it
  pointed to concerns a different topic.
- Mathlib (commit `56a00585`) contains matrix rank, determinants, Schur complements and power series. It
  does not define commutative rank, compressions or minimal compression size, and does not contain these
  results.
- Our searches found no other Lean formalization of results on commutative versus non-commutative rank
  gaps. A Lean development on rank tests for noncommutative rational formulas (M. Schroeder, 2026) exists;
  its description does not mention matrix spaces, compressions or minimal compression size, or compare
  commutative and non-commutative rank.
- The bound `ncrk ≤ 2r − s₂(r)` is the result of the companion paper. It is reproved here over infinite
  fields as a step towards `Δ ≥ 1`. The only other Lean development of these notions we know of is the
  companion formalization of that bound, whose definitions are restated here.
