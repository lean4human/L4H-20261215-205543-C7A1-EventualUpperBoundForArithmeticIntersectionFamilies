import Target

/-!
A family with one member more than the conjectured bound, for every ground set of size at least five.
All sets that contain the point three and have at most three elements give exactly the bound.
Two of them, with the other points one, four and two, five, are no arithmetic progressions.
They are replaced by the three intervals from one to four, from two to five and from one to five.
In the code each member is described by its points other than three.
-/

open Finset

/-- The pairs whose union with the point three is removed. -/
def removed : Finset (Finset ℕ) := {{2, 5}, {1, 4}}

/-- The larger sets, without the point three. -/
def added : Finset (Finset ℕ) := {{1, 2, 4}, {2, 4, 5}, {1, 2, 4, 5}}

/-- The ground set without the point three. -/
def ground (n : ℕ) : Finset ℕ := (Icc 1 n).erase 3

/-- All sets with at most two points other than three. -/
def small (n : ℕ) : Finset (Finset ℕ) :=
  powersetCard 0 (ground n) ∪ powersetCard 1 (ground n) ∪ powersetCard 2 (ground n)

/-- The members of the family without the point three. -/
def core (n : ℕ) : Finset (Finset ℕ) := (small n \ removed) ∪ added

theorem mem_small {n : ℕ} {a : Finset ℕ} : a ∈ small n ↔ a ⊆ ground n ∧ a.card ≤ 2 := by
  simp only [small, mem_union, mem_powersetCard]
  constructor
  · rintro ((h | h) | h) <;> exact ⟨h.1, by omega⟩
  · rintro ⟨h, h2⟩
    have : a.card = 0 ∨ a.card = 1 ∨ a.card = 2 := by omega
    tauto

theorem card_small {n : ℕ} (hn : 5 ≤ n) : (small n).card = (n - 1).choose 2 + n := by
  have hg : (ground n).card = n - 1 := by
    rw [ground, card_erase_of_mem (by simp; omega), Nat.card_Icc]
    omega
  have h1 : Disjoint (powersetCard 0 (ground n)) (powersetCard 1 (ground n)) :=
    pairwise_disjoint_powersetCard _ (by norm_num)
  have h2 : Disjoint (powersetCard 0 (ground n) ∪ powersetCard 1 (ground n))
      (powersetCard 2 (ground n)) :=
    disjoint_union_left.2 ⟨pairwise_disjoint_powersetCard _ (by norm_num),
      pairwise_disjoint_powersetCard _ (by norm_num)⟩
  rw [small, card_union_of_disjoint h2, card_union_of_disjoint h1, card_powersetCard,
    card_powersetCard, card_powersetCard, hg, Nat.choose_zero_right, Nat.choose_one_right]
  omega

theorem base_subset {n : ℕ} (hn : 5 ≤ n) : ({1, 2, 4, 5} : Finset ℕ) ⊆ ground n := by
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  simp only [ground, mem_erase, mem_Icc]
  omega

theorem card_core {n : ℕ} (hn : 5 ≤ n) : (n - 1).choose 2 + n < (core n).card := by
  have h1 : removed ⊆ small n := by
    intro a ha
    have h : a ⊆ {1, 2, 4, 5} ∧ a.card ≤ 2 := by
      revert a
      decide
    exact mem_small.2 ⟨h.1.trans (base_subset hn), h.2⟩
  have h2 : Disjoint (small n \ removed) added := by
    rw [disjoint_left]
    intro a ha hb
    have h3 := (mem_small.1 (mem_sdiff.1 ha).1).2
    have h4 : 2 < a.card := by
      clear ha h3
      revert a
      decide
    omega
  have h5 : removed.card = 2 := by decide
  have h6 : added.card = 3 := by decide
  rw [core, card_union_of_disjoint h2, card_sdiff_of_subset h1, card_small hn, h5, h6]
  omega

/-- The point three alone or with one more point is an arithmetic progression. -/
theorem progression_small {c : Finset ℕ} (hc : c.card ≤ 1) :
    erdos272NonemptyArithmeticProgression (insert 3 c) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with h | h
  · rw [card_eq_zero.1 h]
    exact ⟨3, 1, 1, by norm_num, by norm_num, by decide⟩
  · obtain ⟨y, rfl⟩ := card_eq_one.1 h
    rcases lt_trichotomy y 3 with hy | rfl | hy
    · refine ⟨y, 3 - y, 2, by omega, by norm_num, ?_⟩
      ext x
      simp only [mem_insert, mem_singleton, mem_image, mem_range]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨1, by norm_num, by omega⟩
        · exact ⟨0, by norm_num, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        interval_cases j <;> omega
    · exact ⟨3, 1, 1, by norm_num, by norm_num, by decide⟩
    · refine ⟨3, y - 3, 2, by omega, by norm_num, ?_⟩
      ext x
      simp only [mem_insert, mem_singleton, mem_image, mem_range]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨0, by norm_num, by omega⟩
        · exact ⟨1, by norm_num, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        interval_cases j <;> omega

/-- The remaining pairs inside the interval from one to five. -/
theorem progression_pair : ∀ c ∈ ({1, 2, 4, 5} : Finset ℕ).powerset, c.card = 2 → c ∉ removed →
    ∃ a ∈ range 6, ∃ d ∈ range 6, ∃ l ∈ range 6, 0 < d ∧ 0 < l ∧
      insert 3 c = (range l).image fun j => a + j * d := by
  decide +kernel

/-- The larger sets meet in intervals. -/
theorem progression_added : ∀ a ∈ added, ∀ b ∈ added, a ≠ b →
    ∃ s ∈ range 6, ∃ d ∈ range 6, ∃ l ∈ range 6, 0 < d ∧ 0 < l ∧
      insert 3 (a ∩ b) = (range l).image fun j => s + j * d := by
  decide +kernel

theorem added_subset : ∀ b ∈ added, b ⊆ ({1, 2, 4, 5} : Finset ℕ) := by decide

theorem mixed {n : ℕ} {a b : Finset ℕ} (ha : a ∈ small n \ removed) (hb : b ∈ added) :
    erdos272NonemptyArithmeticProgression (insert 3 (a ∩ b)) := by
  obtain ⟨h1, h2⟩ := mem_sdiff.1 ha
  have h3 := (mem_small.1 h1).2
  have h4 : (a ∩ b).card ≤ a.card := card_le_card inter_subset_left
  by_cases h : (a ∩ b).card ≤ 1
  · exact progression_small h
  · have h5 : a ∩ b = a := eq_of_subset_of_card_le inter_subset_left (by omega)
    obtain ⟨s, -, d, -, l, -, hd, hl, he⟩ := progression_pair (a ∩ b)
      (mem_powerset.2 (inter_subset_right.trans (added_subset b hb))) (by omega) (by rwa [h5])
    exact ⟨s, d, l, hd, hl, he⟩

theorem core_progression {n : ℕ} {a b : Finset ℕ} (ha : a ∈ core n) (hb : b ∈ core n)
    (hab : a ≠ b) : erdos272NonemptyArithmeticProgression (insert 3 (a ∩ b)) := by
  rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
  · refine progression_small ?_
    by_contra h
    have h1 := (mem_small.1 (mem_sdiff.1 ha).1).2
    have h2 := (mem_small.1 (mem_sdiff.1 hb).1).2
    have h3 : a ∩ b = a := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h4 : a ∩ b = b := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hab (h3.symm.trans h4)
  · exact mixed ha hb
  · rw [inter_comm]
    exact mixed hb ha
  · obtain ⟨s, -, d, -, l, -, hd, hl, he⟩ := progression_added a ha b hb hab
    exact ⟨s, d, l, hd, hl, he⟩

theorem core_subset {n : ℕ} (hn : 5 ≤ n) {a : Finset ℕ} (ha : a ∈ core n) : a ⊆ ground n := by
  rcases mem_union.1 ha with ha | ha
  · exact (mem_small.1 (mem_sdiff.1 ha).1).1
  · exact (added_subset a ha).trans (base_subset hn)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨n₀, H⟩
  have hn : 5 ≤ n₀ + 5 := by omega
  have h := H (n₀ + 5) (by omega) ((core (n₀ + 5)).image (insert 3)) ?_ ?_
  · rw [card_image_of_injOn] at h
    · exact absurd (card_core hn) (not_lt.2 h)
    · intro a ha b hb hab
      have h3 : ∀ c ∈ core (n₀ + 5), 3 ∉ c := fun c hc h3 => by
        simpa [ground] using core_subset hn hc h3
      have e := congrArg (fun s => s.erase 3) hab
      simpa [erase_insert (h3 a ha), erase_insert (h3 b hb)] using e
  · intro A hA
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hA
    exact insert_subset (by simp) ((core_subset hn ha).trans (erase_subset _ _))
  · intro A hA B hB hAB
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hA
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hB
    rw [← insert_inter_distrib]
    exact core_progression ha hb fun e => hAB (by rw [e])
