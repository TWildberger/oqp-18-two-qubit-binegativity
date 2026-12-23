# Open Quantum Problem #18: Qubit Bi-Negativity — Ishizaka's Two-Qubit Positivity Theorem (`Lean v4.36.0`)

Unconditional **Lean `v4.36.0`** formalization over stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of **Open Quantum Problem 18** (*Qubit bi-negativity*, [oqp.iqoqi.oeaw.ac.at/qubit-bi-negativity](https://oqp.iqoqi.oeaw.ac.at/qubit-bi-negativity)), posed by **Audenaert, De Moor, Vollbrecht, and Werner (2002)** and solved by **Ishizaka (2004, *Phys. Rev. A* 69, 020301(R))**, aligned character-for-character with [`FormalConjectures/OpenQuantumProblems/18.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88/FormalConjectures/OpenQuantumProblems/18.lean) at commit `e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88`.

## Verified Public Theorem (`comparator.json`)

All upstream definitions and helper theorems (`IsDensityMatrix`, `partialTranspose`, `partialTranspose_partialTranspose`, `IsHermitian.partialTranspose`) in `Challenge.lean` and `Solution.lean` match `FormalConjectures/OpenQuantumProblems/18.lean` verbatim. `comparator.json` verifies the public target theorem:

- **`OpenQuantumProblem18.qubit_binegativity`** *(Ishizaka 2004)*:
  ```lean
  theorem qubit_binegativity :
      ∀ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsDensityMatrix σ →
        (partialTranspose (cfc (fun x : ℝ => |x|) (partialTranspose σ))).PosSemidef
  ```
  For every two-qubit density matrix $\sigma$ on $\mathbb{C}^2 \otimes \mathbb{C}^2$, the bi-negativity $\lvert \sigma^{T_2} \rvert^{T_2}$ (where $\lvert X \rvert$ is defined via stock Mathlib's unbundled continuous functional calculus `cfc (fun x : ℝ => |x|)`) is positive semidefinite.

## Supporting Proof Architecture (`OQP18Proofs.lean`)

1. **Sanpera–Tarrach–Vidal Spectrum Bound (`OQP18Proofs.at_most_one_neg_eigenvalue`):** Every 2D subspace of $\mathbb{C}^2 \otimes \mathbb{C}^2$ contains a nonzero rank-1 product vector $a \otimes b$ obtained by solving a complex quadratic determinant equation; since $\langle a \otimes b, \sigma^{T_2}(a \otimes b)\rangle = \langle a \otimes \bar{b}, \sigma(a \otimes \bar{b})\rangle \ge 0$, $X = \sigma^{T_2}$ has at most one negative eigenvalue.
2. **Functional Calculus Rank-1 Decomposition:** Using `Matrix.IsHermitian.cfc_eq` and `spectral_theorem`, if $X \succeq 0$ then $|X|^{T_2} = X^{T_2} = \sigma \succeq 0$; if $X$ has one negative eigenvalue $-\mu < 0$ with normalized eigenvector $\psi$, then $P := X + \mu |\psi\rangle\langle\psi| \succeq 0$ satisfies $P \psi = 0$, $\sigma = P^{T_2} - \mu (|\psi\rangle\langle\psi|)^{T_2}$, and $|X|^{T_2} = P^{T_2} + \mu (|\psi\rangle\langle\psi|)^{T_2}$.
3. **Schmidt Factorization & `(3+1)` Partial-Bell Bordered-Adjugate Determinant Proof (`OQP18Proofs.sigmaPlus_posSemidef`):** Local $U(2) \otimes U(2)$ Schmidt factorization reduces $\psi$ to $c|00\rangle + s|11\rangle$ ($c \ge s \ge 0$, $c^2 + s^2 = 1$). For $s > 0$, diagonal congruence transforms $\sigma$ and $|X|^{T_2}$ to normalized $4 \times 4$ matrices $\widehat{\Sigma}_-$ and $\widehat{\Sigma}_+$ parametrized by a $3 \times 3$ PSD matrix $\widetilde{N} \succeq 0$ and ratio $r = c^2 / s^2 > 0$, satisfying the exact polynomial identity *(algebraic simplification of Ishizaka's two-qubit positivity bound derived by Gemini Carbon under Tyler Wildberger's direction; novelty unknown)*:
   $$r \big( \det \widehat{\Sigma}_+ - \det \widehat{\Sigma}_- - 4 \det \widetilde{N} \big) = (r - 1)^2 \big( 2a(b_1 b_2 - a^2 - 1) - 2b_2 |p|^2 - 2b_1 |q|^2 - 4a \operatorname{Re}(pq) \big) \ge 0,$$
   together with strict $3 \times 3$ positivity on $\mathrm{span}\{|00\rangle, |11\rangle, |\Psi^+\rangle\}$ and bordered $3 \times 3$ adjugate completion of squares.

## Build & Multi-Kernel Audit

```bash
lake exe cache get
LEAN_NUM_THREADS=4 lake build Challenge Solution Audit
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
# Linux 6-kernel bubblewrap audit:
lake comparator --paranoid --config comparator.json
```
