import Target

/-- Szabó's two modifications of the family centered at five on nine points. -/
private def seedFamily : Finset (Finset ℕ) :=
  {{5},
   {1, 5}, {2, 5}, {3, 5}, {4, 5},
   {5, 6}, {5, 7}, {5, 8}, {5, 9},
   {1, 2, 5}, {1, 3, 5}, {1, 4, 5}, {1, 5, 6},
   {1, 5, 8}, {1, 5, 9}, {2, 3, 5}, {2, 4, 5},
   {2, 5, 6}, {2, 5, 7}, {2, 5, 8}, {2, 5, 9},
   {3, 4, 5}, {3, 5, 7}, {3, 5, 8}, {4, 5, 6},
   {4, 5, 8}, {4, 5, 9}, {5, 6, 7}, {5, 6, 8},
   {5, 6, 9}, {5, 7, 8}, {5, 7, 9}, {5, 8, 9},
   {1, 3, 5, 7}, {3, 4, 5, 6}, {3, 5, 7, 9}, {4, 5, 6, 7},
   {1, 3, 5, 7, 9}, {3, 4, 5, 6, 7}}

private def admissible (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A ⊆ Finset.Icc 1 n ∧ 5 ∈ A) ∧
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → erdos272NonemptyArithmeticProgression (A ∩ B)

private def progressionStart (S : Finset ℕ) : ℕ :=
  S.fold min 10 id

private def progressionStep (S : Finset ℕ) : ℕ :=
  let other := S.erase (progressionStart S)
  if other = ∅ then 1 else other.fold min 10 id - progressionStart S

private theorem seed_admissible : admissible 9 seedFamily := by
  constructor
  · decide +kernel
  · have checked : ∀ A ∈ seedFamily, ∀ B ∈ seedFamily, A ≠ B →
        let S := A ∩ B
        0 < progressionStep S ∧ 0 < S.card ∧
          S = (Finset.range S.card).image (fun j => progressionStart S + j * progressionStep S) := by
      decide +kernel
    intro A hA B hB hne
    obtain ⟨hd, hl, heq⟩ := checked A hA B hB hne
    exact ⟨progressionStart (A ∩ B), progressionStep (A ∩ B), (A ∩ B).card, hd, hl, heq⟩

private theorem single_is_progression (a : ℕ) : erdos272NonemptyArithmeticProgression {a} := by
  exact ⟨a, 1, 1, by decide, by decide, by simp [Finset.range_one]⟩

private theorem pair_is_progression (a b : ℕ) (hab : a < b) :
    erdos272NonemptyArithmeticProgression {a, b} := by
  refine ⟨a, b - a, 2, by omega, by decide, ?_⟩
  rw [show Finset.range 2 = {0, 1} by decide]
  simp [Nat.add_sub_of_le hab.le]

private theorem small_intersection {A : Finset ℕ} {b fresh : ℕ}
    (hcenter : 5 ∈ A) (hnew : fresh ∉ A) :
    erdos272NonemptyArithmeticProgression (A ∩ {b, 5, fresh}) := by
  by_cases hb : b ∈ A
  · have heq : A ∩ {b, 5, fresh} = ({b, 5} : Finset ℕ) := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hnew hz).elim
      · rintro (rfl | rfl)
        · exact ⟨hb, Or.inl rfl⟩
        · exact ⟨hcenter, Or.inr (Or.inl rfl)⟩
    rw [heq]
    rcases lt_trichotomy b 5 with hlt | rfl | hgt
    · exact pair_is_progression b 5 hlt
    · simpa using single_is_progression 5
    · rw [Finset.pair_comm]
      exact pair_is_progression 5 b hgt
  · have heq : A ∩ {b, 5, fresh} = ({5} : Finset ℕ) := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, rfl | rfl | rfl⟩
        · exact (hb hz).elim
        · rfl
        · exact (hnew hz).elim
      · rintro rfl
        exact ⟨hcenter, Or.inr (Or.inl rfl)⟩
    rw [heq]
    exact single_is_progression 5

private def nextSets (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).image (fun b => {b, 5, n + 1})

private theorem nextSets_card (n : ℕ) : (nextSets n).card = n := by
  rw [nextSets, Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb heq
    have ha' := (Finset.mem_Icc.mp ha).2
    have hb' := (Finset.mem_Icc.mp hb).2
    change ({a, 5, n + 1} : Finset ℕ) = {b, 5, n + 1} at heq
    have hab : a ∈ ({b, 5, n + 1} : Finset ℕ) := by
      rw [← heq]
      exact Finset.mem_insert_self _ _
    have hba : b ∈ ({a, 5, n + 1} : Finset ℕ) := by
      rw [heq]
      exact Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hab hba
    omega

private theorem nextSets_disjoint {n : ℕ} {F : Finset (Finset ℕ)} (hF : admissible n F) :
    Disjoint F (nextSets n) := by
  rw [Finset.disjoint_left]
  intro A hA hnew
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hnew
  have hfresh : n + 1 ∈ ({b, 5, n + 1} : Finset ℕ) := by simp
  have impossible := (Finset.mem_Icc.mp ((hF.1 _ hA).1 hfresh)).2
  omega

private theorem extend_admissible {n : ℕ} (hn : 9 ≤ n) {F : Finset (Finset ℕ)}
    (hF : admissible n F) : admissible (n + 1) (F ∪ nextSets n) := by
  have h5 : 5 < n + 1 := by omega
  have hfresh : ∀ A ∈ F, n + 1 ∉ A := by
    intro A hA hz
    have hle := (Finset.mem_Icc.mp ((hF.1 _ hA).1 hz)).2
    omega
  constructor
  · intro A hA
    rcases Finset.mem_union.mp hA with hold | hnew
    · obtain ⟨hsub, hc⟩ := hF.1 A hold
      refine ⟨?_, hc⟩
      intro z hz
      obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp (hsub hz)
      exact Finset.mem_Icc.mpr ⟨hl, by omega⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hnew
      obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hb
      refine ⟨?_, by simp⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro A hA B hB hne
    rcases Finset.mem_union.mp hA with ha | ha <;>
      rcases Finset.mem_union.mp hB with hb | hb
    · exact hF.2 A ha B hb hne
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
      exact small_intersection (hF.1 A ha).2 (hfresh A ha)
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
      rw [Finset.inter_comm]
      exact small_intersection (hF.1 B hb).2 (hfresh B hb)
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
      have hab : a ≠ b := fun h => hne (by rw [h])
      have heq : ({a, 5, n + 1} : Finset ℕ) ∩ {b, 5, n + 1} = {5, n + 1} := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hza | hz, hzb | _⟩
          · exact (hab (hza.symm.trans hzb)).elim
          · assumption
          · exact hz
          · exact hz
        · intro hz
          exact ⟨Or.inr hz, Or.inr hz⟩
      rw [heq]
      exact pair_is_progression 5 (n + 1) h5

private theorem bound_increment {n : ℕ} (hn : 9 ≤ n) :
    Nat.choose (n + 1 - 1) 2 + (n + 1) = Nat.choose (n - 1) 2 + n + n := by
  have heq : n = (n - 1) + 1 := by omega
  have hchoose : n.choose 2 = (n - 1) + (n - 1).choose 2 := by
    calc
      n.choose 2 = ((n - 1) + 1).choose (1 + 1) := by rw [← heq]
      _ = (n - 1) + (n - 1).choose 2 := by simp [Nat.choose_succ_succ]
  rw [Nat.add_sub_cancel]
  omega

private theorem large_families (n : ℕ) (hn : 9 ≤ n) :
    ∃ F : Finset (Finset ℕ), admissible n F ∧
      Nat.choose (n - 1) 2 + n < F.card := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨seedFamily, seed_admissible, by decide⟩
  | succ n hn ih =>
      obtain ⟨F, hF, hcard⟩ := ih
      refine ⟨F ∪ nextSets n, extend_admissible hn hF, ?_⟩
      rw [Finset.card_union_of_disjoint (nextSets_disjoint hF), nextSets_card, bound_increment hn]
      exact Nat.add_lt_add_right hcard n

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro proposed
  obtain ⟨n₀, h₀⟩ := proposed
  let n := max 9 (n₀ + 1)
  have hn : 9 ≤ n := le_max_left _ _
  have hg : n₀ < n := lt_of_lt_of_le (Nat.lt_succ_self n₀) (le_max_right _ _)
  obtain ⟨F, hF, hcard⟩ := large_families n hn
  exact (not_lt_of_ge (h₀ n hg F (fun A hA => (hF.1 A hA).1) hF.2)) hcard
