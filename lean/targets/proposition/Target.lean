import Mathlib

open scoped Pointwise

/-- Ordinary sums of exactly h elements, with repetitions allowed. -/
def NathansonP18b.sumset (A : Finset ℤ) : ℕ → Finset ℤ
  | 0 => {0}
  | h + 1 => NathansonP18b.sumset A h + A

/-- Sums over h-element subsets, with duplicate sum values merged. -/
def NathansonP18b.restrictedSumset (A : Finset ℤ) (h : ℕ) : Finset ℤ :=
  (A.powersetCard h).image fun S => S.sum id

def NathansonP18b.sizes (A : Finset ℤ) (h : ℕ) : ℕ × ℕ :=
  ((NathansonP18b.sumset A h).card, (NathansonP18b.restrictedSumset A h).card)

def NathansonP18b.witnessBound (h k : ℕ) : ℕ :=
  Nat.factorial (k - 1) * h ^ (k - 1)

/-- Enumerate the pairs by testing all k-element sets in a closed integer interval. -/
def NathansonP18b.spectrum (h k : ℕ) : Finset (ℕ × ℕ) :=
  let interval := Finset.Icc (0 : ℤ) (NathansonP18b.witnessBound h k : ℤ)
  (interval.powersetCard k).image fun A => NathansonP18b.sizes A h

/-- Nathanson's Problem 18b as the correctness of an explicit finite enumeration. -/
def wishpool_target_prop : Prop :=
  ∀ (h k : ℕ), 0 < h → 0 < k → ∀ pair : ℕ × ℕ,
    pair ∈ NathansonP18b.spectrum h k ↔
      ∃ A : Finset ℤ, A.card = k ∧ NathansonP18b.sizes A h = pair
