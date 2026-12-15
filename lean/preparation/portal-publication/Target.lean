import Mathlib

def erdos272NonemptyArithmeticProgression (S : Finset ℕ) : Prop :=
  ∃ a d length : ℕ, 0 < d ∧ 0 < length ∧
    S = (Finset.range length).image (fun j => a + j * d)

def wishpool_target_prop : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
    ∀ F : Finset (Finset ℕ),
      (∀ A ∈ F, A ⊆ Finset.Icc 1 n) →
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → erdos272NonemptyArithmeticProgression (A ∩ B)) →
      F.card ≤ Nat.choose (n - 1) 2 + n
