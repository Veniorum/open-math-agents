import OMAReductions.R_oeis_a387889_R1
import Mathlib

open OMA.S_oeis_a387889

lemma oma_aux_a387889_tab : ∀ b : ℕ, b < 47 → ∀ e : ℕ, e < 12 → 2 ≤ b → 2 ≤ e →
    1331 ≤ b ^ e → b ^ e ≤ 2197 →
    (b ^ e = 1331 ∨ b ^ e = 1369 ∨ b ^ e = 1444 ∨ b ^ e = 1521 ∨ b ^ e = 1600 ∨
      b ^ e = 1681 ∨ b ^ e = 1728 ∨ b ^ e = 1764 ∨ b ^ e = 1849 ∨ b ^ e = 1936 ∨
      b ^ e = 2025 ∨ b ^ e = 2048 ∨ b ^ e = 2116 ∨ b ^ e = 2187 ∨ b ^ e = 2197) := by
  intro b hb e he hb2 he2 hlo hhi
  interval_cases e <;> interval_cases b <;> revert hlo hhi <;> decide

lemma oma_aux_a387889_pp {m : ℕ} (hlo : 1331 ≤ m) (hhi : m ≤ 2197) (hp : PerfectPower m) :
    m = 1331 ∨ m = 1369 ∨ m = 1444 ∨ m = 1521 ∨ m = 1600 ∨
      m = 1681 ∨ m = 1728 ∨ m = 1764 ∨ m = 1849 ∨ m = 1936 ∨
      m = 2025 ∨ m = 2048 ∨ m = 2116 ∨ m = 2187 ∨ m = 2197 := by
  obtain ⟨b, e, hb, he, rfl⟩ := hp
  have hb47 : b < 47 := by
    by_contra hgt
    have hge : 47 ≤ b := by omega
    have h1 : 47 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hge 2
    have h2 : b ^ 2 ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
    have h3 : (47 : ℕ) ^ 2 = 2209 := by norm_num
    omega
  have he12 : e < 12 := by
    by_contra hgt
    have h1 : 2 ^ 12 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ e ≤ b ^ e := Nat.pow_le_pow_left hb e
    have h3 : (2 : ℕ) ^ 12 = 4096 := by norm_num
    omega
  exact oma_aux_a387889_tab b hb47 e he12 hb he hlo hhi

lemma oma_aux_a387889_gap1 : GapAt 1331 38 := by
  refine ⟨⟨665, by norm_num⟩, ⟨684, by norm_num⟩, by norm_num,
    ⟨11, 3, by norm_num, by norm_num, by norm_num⟩,
    ⟨37, 2, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  intro n h1 h2 hp
  have h3 := oma_aux_a387889_pp (by omega) (by omega) hp
  omega

lemma oma_aux_a387889_gap2 : GapAt 2187 10 := by
  refine ⟨⟨1093, by norm_num⟩, ⟨1098, by norm_num⟩, by norm_num,
    ⟨3, 7, by norm_num, by norm_num, by norm_num⟩,
    ⟨13, 3, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  intro n h1 h2 hp
  have h3 := oma_aux_a387889_pp (by omega) (by omega) hp
  omega

lemma oma_aux_a387889_none : ∀ n : ℕ, 1331 < n → n < 2187 → ∀ g, ¬ GapAt n g := by
  intro n h1 h2 g hg
  obtain ⟨hodd, hodd2, hpos, hp1, hp2, hbetween⟩ := hg
  have hn := oma_aux_a387889_pp (by omega) (by omega) hp1
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨j, hj⟩ := hodd2
  have hcase : n = 1369 ∨ n = 1521 ∨ n = 1681 ∨ n = 1849 ∨ n = 2025 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl
  · have hle : 1369 + g ≤ 1444 := by
      by_contra hgt
      exact hbetween 1444 (by norm_num) (by omega)
        ⟨38, 2, by norm_num, by norm_num, by norm_num⟩
    have h3 := oma_aux_a387889_pp (by omega) (by omega) hp2
    omega
  · have hle : 1521 + g ≤ 1600 := by
      by_contra hgt
      exact hbetween 1600 (by norm_num) (by omega)
        ⟨40, 2, by norm_num, by norm_num, by norm_num⟩
    have h3 := oma_aux_a387889_pp (by omega) (by omega) hp2
    omega
  · have hle : 1681 + g ≤ 1728 := by
      by_contra hgt
      exact hbetween 1728 (by norm_num) (by omega)
        ⟨12, 3, by norm_num, by norm_num, by norm_num⟩
    have h3 := oma_aux_a387889_pp (by omega) (by omega) hp2
    omega
  · have hle : 1849 + g ≤ 1936 := by
      by_contra hgt
      exact hbetween 1936 (by norm_num) (by omega)
        ⟨44, 2, by norm_num, by norm_num, by norm_num⟩
    have h3 := oma_aux_a387889_pp (by omega) (by omega) hp2
    omega
  · have hle : 2025 + g ≤ 2048 := by
      by_contra hgt
      exact hbetween 2048 (by norm_num) (by omega)
        ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
    have h3 := oma_aux_a387889_pp (by omega) (by omega) hp2
    omega

theorem OMA.solution : OMA.R_oeis_a387889_R1.H1 := by
  show DescentTo 10
  exact ⟨1331, 2187, 38, by norm_num, by norm_num, oma_aux_a387889_gap1,
    oma_aux_a387889_gap2, oma_aux_a387889_none⟩
