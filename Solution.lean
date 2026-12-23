/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
import OQP18Proofs

/-!
# Open Quantum Problem 18: Qubit bi-negativity (`Solution.lean`)

Matches `Challenge.lean` and `FormalConjectures/OpenQuantumProblems/18.lean` (commit
`e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88`) declaration-for-declaration and proves Ishizaka's
two-qubit bi-negativity theorem (`OpenQuantumProblem18.qubit_binegativity`) unconditionally over
stock Mathlib `v4.36.0` (`0 sorry`, `0 admit`, `0 native_decide`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace OpenQuantumProblem18

variable {n m : Type*}

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial transpose $X^{T_2}$ on the second factor, defined by
$(A \otimes B)^{T_2} = A \otimes B^\intercal$ on simple tensors and extended linearly. -/
def partialTranspose (X : Matrix (n × m) (n × m) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun i j => X (i.1, j.2) (j.1, i.2)

/-- The partial transpose is an involution. -/
theorem partialTranspose_partialTranspose (X : Matrix (n × m) (n × m) ℂ) :
    partialTranspose (partialTranspose X) = X := by
  ext i j
  simp [partialTranspose]

/-- The partial transpose of a Hermitian matrix is Hermitian, so its absolute value is defined by
the functional calculus. -/
theorem IsHermitian.partialTranspose {X : Matrix (n × m) (n × m) ℂ} (hX : X.IsHermitian) :
    (partialTranspose X).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by
    simpa [OpenQuantumProblem18.partialTranspose] using hX.apply (i.1, j.2) (j.1, i.2)

/--
**Open Quantum Problem 18.** For every two-qubit state $\sigma$, the bi-negativity
$\lvert \sigma^{T_2} \rvert^{T_2}$ is positive semidefinite. This was proved by Ishizaka [Is04].

The absolute value $\lvert X \rvert$ of the Hermitian matrix $X = \sigma^{T_2}$ is given by the
functional calculus for $x \mapsto \lvert x \rvert$. It equals $\sqrt{X^\dagger X}$.
-/
theorem qubit_binegativity :
    ∀ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsDensityMatrix σ →
      (partialTranspose (cfc (fun x : ℝ => |x|) (partialTranspose σ))).PosSemidef := by
  intro σ hσ
  exact OQP18Proofs.qubit_binegativity_posSemidef σ hσ.1

end OpenQuantumProblem18
