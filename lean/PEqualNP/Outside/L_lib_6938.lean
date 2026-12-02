import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_6938 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 17 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1775647146 : Nat) + (3062910845 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1775647146 : Nat) + (3062910845 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1775647146 : Nat) + (3062910845 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
        ∀ i, P j i = P k i → Q j k i = P j i) →
      n ≤ cover.card := by
    intro n P Q hP hQ
    have hin : ∀ j, ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if P j i then 1 else 0) :=
      fun j => (h (P j)).1 (hP j)
    choose f hf hfx using hin
    have hinj : Function.Injective f := by
      intro j k hjk
      by_contra hne
      obtain ⟨hQf, hQa⟩ := hQ j k hne
      have hT : Nat.testBit ((1775647146 : Nat) + (3062910845 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
        refine (h (Q j k)).2 ⟨f j, hf j, fun i => ?_⟩
        have e1 := hfx j i
        have e2 := hfx k i
        rw [← hjk] at e2
        by_cases hpq : P j i = P k i
        · rcases e1 with e1 | e1
          · exact Or.inl e1
          · right
            rw [hQa i hpq]
            exact e1
        · rcases e1 with e1 | e1
          · exact Or.inl e1
          · rcases e2 with e2 | e2
            · exact Or.inl e2
            · exfalso
              rw [e1] at e2
              revert hpq e2
              generalize P j i = a
              generalize P k i = b
              cases a <;> cases b <;> decide
      rw [hQf] at hT
      exact Bool.false_ne_true hT
    have hg : Function.Injective (fun j => (⟨f j, hf j⟩ : cover)) :=
      fun j k e => hinj (congrArg Subtype.val e)
    have hle := Fintype.card_le_of_injective _ hg
    simpa [Fintype.card_coe, Fintype.card_fin] using hle
  have hn := key 18 (fun j i => Nat.testBit (([5, 12, 17, 18, 20, 23, 24, 27, 29, 30, 35, 36, 40, 46, 57, 58, 60, 63] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 4, 21, 0, 4, 21, 0, 9, 21, 4, 33, 4, 0, 4, 9, 0, 4, 15, 4, 0, 0, 0, 4, 4, 28, 9, 28, 14, 0, 4, 44, 14, 9, 10, 28, 14, 21, 0, 0, 16, 16, 19, 16, 19, 21, 16, 19, 0, 0, 0, 25, 16, 16, 19, 0, 0, 16, 0, 16, 19, 16, 19, 16, 26, 2, 0, 0, 2, 16, 26, 16, 19, 4, 4, 16, 16, 0, 21, 16, 16, 21, 28, 0, 4, 0, 4, 16, 16, 28, 21, 21, 4, 19, 19, 21, 0, 16, 19, 21, 31, 19, 4, 0, 6, 19, 19, 21, 31, 0, 28, 16, 16, 16, 16, 0, 25, 25, 26, 0, 0, 56, 10, 25, 26, 28, 25, 9, 9, 19, 19, 16, 19, 25, 0, 25, 26, 19, 0, 9, 10, 25, 26, 25, 31, 21, 28, 21, 16, 21, 21, 25, 25, 0, 28, 9, 4, 9, 14, 25, 25, 28, 31, 4, 14, 16, 26, 28, 31, 26, 26, 28, 0, 2, 4, 10, 14, 25, 26, 28, 31, 33, 0, 19, 2, 0, 19, 0, 19, 9, 2, 0, 33, 33, 39, 33, 50, 33, 39, 4, 4, 0, 0, 4, 4, 0, 0, 4, 4, 33, 0, 44, 44, 33, 44, 44, 39, 0, 44, 0, 0, 0, 0, 56, 9, 9, 10, 33, 44, 0, 44, 56, 56, 44, 44, 4, 14, 0, 2, 4, 6, 10, 10, 14, 14, 39, 44, 44, 0, 44, 62, 44, 47, 9, 9, 25, 16, 16, 19, 25, 25, 25, 25, 33, 33, 56, 44, 0, 56, 56, 59, 0, 10, 16, 26, 16, 19, 26, 26, 25, 26, 50, 44, 56, 62, 56, 0, 56, 59, 4, 28, 16, 16, 28, 21, 28, 25, 28, 28, 33, 44, 44, 44, 56, 56, 0, 62, 15, 14, 19, 19, 21, 31, 25, 31, 31, 31, 39, 39, 44, 47, 59, 59, 62, 0] : List Nat).getD (j.val * 18 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
