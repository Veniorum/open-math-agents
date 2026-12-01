import OMAReductions.R_oeis_a070931_R1
import Mathlib

def oma_aux_D : List Nat := [0, 0, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24]

def oma_aux_E : List Nat := [0, 0, 2, 5, 7, 11, 14, 18, 22, 26, 31, 36, 41, 46, 52, 58, 63, 70, 76, 82, 89, 96, 103, 110, 117, 124, 132, 140, 148, 156, 164, 172, 181, 189, 198, 207, 215, 225, 234, 243, 252, 262, 272, 281, 291, 301, 311, 322, 332, 342, 353, 364, 374, 385, 396, 407, 419, 430, 441, 453, 464, 476, 488, 500, 511, 524, 536, 548, 560, 573, 585, 598, 610, 623, 636, 649, 662, 675, 688, 702, 715, 728, 742, 756, 769, 783, 797, 811, 825, 839, 853, 868, 882, 896, 911, 925, 940, 955, 970, 985, 999, 1015, 1030, 1045, 1060, 1075, 1091, 1106, 1122, 1137, 1153, 1169, 1185, 1201, 1217, 1233, 1249, 1265, 1281, 1298, 1314]

theorem oma_aux_check : ∀ k : ℕ, k < 121 → 1 ≤ k →
    (oma_aux_D.getD k 0) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ (oma_aux_D.getD k 0 + 1) ^ 3 ∧
    (oma_aux_E.getD k 0) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ (oma_aux_E.getD k 0 + 1) ^ 2 ∧
    ((oma_aux_D.getD k 0 + 1) ^ 3 - k ^ 2 = (oma_aux_E.getD k 0 + 1) ^ 2 - k ^ 3 ↔
      (k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120)) := by
  decide +kernel

theorem oma_aux_minCube (k d : ℕ) (h1 : d ^ 3 < k ^ 2) (h2 : k ^ 2 ≤ (d + 1) ^ 3) :
    OMA.S_oeis_a070931.minCube k = (d + 1) ^ 3 - k ^ 2 := by
  have hmem : ((d + 1) ^ 3 - k ^ 2) ∈ {v : ℕ | ∃ x : ℤ, x ^ 3 - (k : ℤ) ^ 2 = v} := by
    refine ⟨(d : ℤ) + 1, ?_⟩
    push_cast [Nat.cast_sub h2] <;> ring
  unfold OMA.S_oeis_a070931.minCube
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨_, hmem⟩
    rintro v ⟨x, hx⟩
    have h1' : (d : ℤ) ^ 3 < (k : ℤ) ^ 2 := by exact_mod_cast h1
    have hv : (0 : ℤ) ≤ (v : ℤ) := Nat.cast_nonneg v
    have hxd : (d : ℤ) < x := by
      by_contra hc
      push_neg at hc
      have hm : x ^ 3 ≤ (d : ℤ) ^ 3 :=
        (Odd.strictMono_pow (R := ℤ) (n := 3) ⟨1, by norm_num⟩).monotone hc
      linarith
    have hx3 : ((d : ℤ) + 1) ^ 3 ≤ x ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by omega) 3
    have hz : (d + 1) ^ 3 ≤ v + k ^ 2 := by
      zify
      linarith
    exact Nat.sub_le_iff_le_add.2 hz

theorem oma_aux_minSquare (k e : ℕ) (h1 : e ^ 2 < k ^ 3) (h2 : k ^ 3 ≤ (e + 1) ^ 2) :
    OMA.S_oeis_a070931.minSquare k = (e + 1) ^ 2 - k ^ 3 := by
  have hmem : ((e + 1) ^ 2 - k ^ 3) ∈ {v : ℕ | ∃ x : ℤ, x ^ 2 - (k : ℤ) ^ 3 = v} := by
    refine ⟨(e : ℤ) + 1, ?_⟩
    push_cast [Nat.cast_sub h2] <;> ring
  unfold OMA.S_oeis_a070931.minSquare
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨_, hmem⟩
    rintro v ⟨x, hx⟩
    have h1' : (e : ℤ) ^ 2 < (k : ℤ) ^ 3 := by exact_mod_cast h1
    have hv : (0 : ℤ) ≤ (v : ℤ) := Nat.cast_nonneg v
    have he : (0 : ℤ) ≤ (e : ℤ) + 1 := by positivity
    have hx2 : ((e : ℤ) + 1) ^ 2 ≤ x ^ 2 := by
      by_contra hc
      push_neg at hc
      have ha : x < (e : ℤ) + 1 := by
        by_contra hc2
        push_neg at hc2
        have hp := pow_le_pow_left₀ he hc2 2
        linarith
      have hb : -((e : ℤ) + 1) < x := by
        by_contra hc2
        push_neg at hc2
        have h' : (e : ℤ) + 1 ≤ -x := by omega
        have hp := pow_le_pow_left₀ he h' 2
        have e2 : (-x) ^ 2 = x ^ 2 := by ring
        rw [e2] at hp
        linarith
      have hm := mul_nonneg (by omega : (0 : ℤ) ≤ (e : ℤ) - x) (by omega : (0 : ℤ) ≤ (e : ℤ) + x)
      nlinarith [hm]
    have hz : (e + 1) ^ 2 ≤ v + k ^ 3 := by
      zify
      linarith
    exact Nat.sub_le_iff_le_add.2 hz

theorem OMA.solution : OMA.R_oeis_a070931_R1.H3 := by
  intro k hk
  unfold OMA.S_oeis_a070931.P
  by_cases h0 : 1 ≤ k
  · obtain ⟨a1, a2, a3, a4, a5⟩ := oma_aux_check k hk h0
    rw [oma_aux_minCube k _ a1 a2, oma_aux_minSquare k _ a3 a4]
    constructor
    · rintro ⟨_, h⟩
      exact a5.1 h
    · intro h
      exact ⟨h0, a5.2 h⟩
  · constructor
    · rintro ⟨h, _⟩
      omega
    · intro h
      omega
