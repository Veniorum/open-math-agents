import OMAReductions.R_oeis_a387890_R1

open OMA.S_oeis_a387890

lemma oma_aux_a387890_lo (b e c L : ℕ) (hc : c ^ e < L) (h : L ≤ b ^ e) : c < b := by
  by_contra hlt
  have h3 := Nat.pow_le_pow_left (show b ≤ c by omega) e
  omega

lemma oma_aux_a387890_hi (b e c U : ℕ) (hc : U < c ^ e) (h : b ^ e ≤ U) : b < c := by
  by_contra hlt
  have h3 := Nat.pow_le_pow_left (show c ≤ b by omega) e
  omega

lemma oma_aux_a387890_pp (n : ℕ) (h1 : 85184 ≤ n) (h2 : n ≤ 97344) (hp : PerfectPower n) :
    n = 85184 ∨ n = 85264 ∨ n = 85849 ∨ n = 86436 ∨ n = 87025 ∨ n = 87616 ∨ n = 88209 ∨ n = 88804 ∨ n = 89401 ∨ n = 90000 ∨ n = 90601 ∨ n = 91125 ∨ n = 91204 ∨ n = 91809 ∨ n = 92416 ∨ n = 93025 ∨ n = 93636 ∨ n = 94249 ∨ n = 94864 ∨ n = 95481 ∨ n = 96100 ∨ n = 96721 ∨ n = 97336 ∨ n = 97344 := by
  obtain ⟨b, e, hb, he, rfl⟩ := hp
  have helt : e < 17 := by
    by_contra hge
    have a1 : 2 ^ 17 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a2 : 2 ^ e ≤ b ^ e := Nat.pow_le_pow_left hb e
    have a3 : (2 : ℕ) ^ 17 = 131072 := by norm_num
    omega
  interval_cases e
  · have hb1 := oma_aux_a387890_lo b 2 291 85184 (by norm_num) h1
    have hb2 := oma_aux_a387890_hi b 2 313 97344 (by norm_num) h2
    interval_cases b <;> norm_num
  · have hb1 := oma_aux_a387890_lo b 3 43 85184 (by norm_num) h1
    have hb2 := oma_aux_a387890_hi b 3 47 97344 (by norm_num) h2
    interval_cases b <;> norm_num
  · have hb1 := oma_aux_a387890_lo b 4 17 85184 (by norm_num) h1
    have hb2 := oma_aux_a387890_hi b 4 18 97344 (by norm_num) h2
    omega
  · have hb1 := oma_aux_a387890_lo b 5 9 85184 (by norm_num) h1
    have hb2 := oma_aux_a387890_hi b 5 10 97344 (by norm_num) h2
    omega
  · have hb1 := oma_aux_a387890_lo b 6 6 85184 (by norm_num) h1
    have hb2 := oma_aux_a387890_hi b 6 7 97344 (by norm_num) h2
    omega
  · have hb1 := oma_aux_a387890_lo b 7 5 85184 (by norm_num) h1
    have hb2 := oma_aux_a387890_hi b 7 6 97344 (by norm_num) h2
    omega
  · have hb1 := oma_aux_a387890_lo b 8 4 85184 (by norm_num) h1
    have hb2 := oma_aux_a387890_hi b 8 5 97344 (by norm_num) h2
    omega
  · have hb1 := oma_aux_a387890_lo b 9 3 85184 (by norm_num) h1
    have hb2 := oma_aux_a387890_hi b 9 4 97344 (by norm_num) h2
    omega
  · have hb1 := oma_aux_a387890_lo b 10 3 85184 (by norm_num) h1
    have hb2 := oma_aux_a387890_hi b 10 4 97344 (by norm_num) h2
    omega
  · have hb1 := oma_aux_a387890_lo b 11 2 85184 (by norm_num) h1
    have hb2 := oma_aux_a387890_hi b 11 3 97344 (by norm_num) h2
    omega
  · have hb1 := oma_aux_a387890_lo b 12 2 85184 (by norm_num) h1
    have hb2 := oma_aux_a387890_hi b 12 3 97344 (by norm_num) h2
    omega
  · have hb1 := oma_aux_a387890_lo b 13 2 85184 (by norm_num) h1
    have hb2 := oma_aux_a387890_hi b 13 3 97344 (by norm_num) h2
    omega
  · have hb1 := oma_aux_a387890_lo b 14 2 85184 (by norm_num) h1
    have hb2 := oma_aux_a387890_hi b 14 3 97344 (by norm_num) h2
    omega
  · have hb1 := oma_aux_a387890_lo b 15 2 85184 (by norm_num) h1
    have hb2 := oma_aux_a387890_hi b 15 3 97344 (by norm_num) h2
    omega
  · have hb1 := oma_aux_a387890_lo b 16 2 85184 (by norm_num) h1
    have hb2 := oma_aux_a387890_hi b 16 3 97344 (by norm_num) h2
    omega

lemma oma_aux_a387890_none (n d : ℕ) (h1 : 85184 ≤ n) (h2 : n + d ≤ 97344)
    (hl : ∀ m : ℕ, n < m → m < n + d → ¬ (m = 85184 ∨ m = 85264 ∨ m = 85849 ∨ m = 86436 ∨ m = 87025 ∨ m = 87616 ∨ m = 88209 ∨ m = 88804 ∨ m = 89401 ∨ m = 90000 ∨ m = 90601 ∨ m = 91125 ∨ m = 91204 ∨ m = 91809 ∨ m = 92416 ∨ m = 93025 ∨ m = 93636 ∨ m = 94249 ∨ m = 94864 ∨ m = 95481 ∨ m = 96100 ∨ m = 96721 ∨ m = 97336 ∨ m = 97344)) :
    ∀ m : ℕ, n < m → m < n + d → ¬ PerfectPower m := by
  intro m hm1 hm2 hp
  exact hl m hm1 hm2 (oma_aux_a387890_pp m (by omega) (by omega) hp)

lemma oma_aux_a387890_nogap (n d g : ℕ) (hd0 : 0 < d) (hodd : (n + d) % 2 = 1)
    (hppd : PerfectPower (n + d))
    (hnone : ∀ m : ℕ, n < m → m < n + d → ¬ PerfectPower m) : ¬ GapAt n g := by
  rintro ⟨_, hev2, hg0, _, hpng, hno⟩
  rcases lt_trichotomy g d with h | h | h
  · exact hnone (n + g) (by omega) (by omega) hpng
  · subst h
    rw [Nat.even_iff] at hev2
    omega
  · exact hno (n + d) (by omega) (by omega) hppd

theorem OMA.solution : OMA.R_oeis_a387890_R1.H1 := by
  show DescentTo 8
  refine ⟨85184, 97336, 80, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · refine ⟨⟨42592, by norm_num⟩, ⟨42632, by norm_num⟩, by norm_num,
      ⟨44, 3, by norm_num, by norm_num, by norm_num⟩,
      ⟨292, 2, by norm_num, by norm_num, by norm_num⟩, ?_⟩
    exact oma_aux_a387890_none 85184 80 (by norm_num) (by norm_num)
      (fun m hm1 hm2 hd => by omega)
  · refine ⟨⟨48668, by norm_num⟩, ⟨48672, by norm_num⟩, by norm_num,
      ⟨46, 3, by norm_num, by norm_num, by norm_num⟩,
      ⟨312, 2, by norm_num, by norm_num, by norm_num⟩, ?_⟩
    exact oma_aux_a387890_none 97336 8 (by norm_num) (by norm_num)
      (fun m hm1 hm2 hd => by omega)
  · intro n hn1 hn2 g hg
    have hev := hg.1
    have hl := oma_aux_a387890_pp n (by omega) (by omega) hg.2.2.2.1
    rw [Nat.even_iff] at hev
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · exact oma_aux_a387890_nogap 85264 585 g (by norm_num) (by norm_num)
        ⟨293, 2, by norm_num, by norm_num, by norm_num⟩
        (oma_aux_a387890_none 85264 585 (by norm_num) (by norm_num)
          (fun m hm1 hm2 hd => by omega)) hg
    · omega
    · exact oma_aux_a387890_nogap 86436 589 g (by norm_num) (by norm_num)
        ⟨295, 2, by norm_num, by norm_num, by norm_num⟩
        (oma_aux_a387890_none 86436 589 (by norm_num) (by norm_num)
          (fun m hm1 hm2 hd => by omega)) hg
    · omega
    · exact oma_aux_a387890_nogap 87616 593 g (by norm_num) (by norm_num)
        ⟨297, 2, by norm_num, by norm_num, by norm_num⟩
        (oma_aux_a387890_none 87616 593 (by norm_num) (by norm_num)
          (fun m hm1 hm2 hd => by omega)) hg
    · omega
    · exact oma_aux_a387890_nogap 88804 597 g (by norm_num) (by norm_num)
        ⟨299, 2, by norm_num, by norm_num, by norm_num⟩
        (oma_aux_a387890_none 88804 597 (by norm_num) (by norm_num)
          (fun m hm1 hm2 hd => by omega)) hg
    · omega
    · exact oma_aux_a387890_nogap 90000 601 g (by norm_num) (by norm_num)
        ⟨301, 2, by norm_num, by norm_num, by norm_num⟩
        (oma_aux_a387890_none 90000 601 (by norm_num) (by norm_num)
          (fun m hm1 hm2 hd => by omega)) hg
    · omega
    · omega
    · exact oma_aux_a387890_nogap 91204 605 g (by norm_num) (by norm_num)
        ⟨303, 2, by norm_num, by norm_num, by norm_num⟩
        (oma_aux_a387890_none 91204 605 (by norm_num) (by norm_num)
          (fun m hm1 hm2 hd => by omega)) hg
    · omega
    · exact oma_aux_a387890_nogap 92416 609 g (by norm_num) (by norm_num)
        ⟨305, 2, by norm_num, by norm_num, by norm_num⟩
        (oma_aux_a387890_none 92416 609 (by norm_num) (by norm_num)
          (fun m hm1 hm2 hd => by omega)) hg
    · omega
    · exact oma_aux_a387890_nogap 93636 613 g (by norm_num) (by norm_num)
        ⟨307, 2, by norm_num, by norm_num, by norm_num⟩
        (oma_aux_a387890_none 93636 613 (by norm_num) (by norm_num)
          (fun m hm1 hm2 hd => by omega)) hg
    · omega
    · exact oma_aux_a387890_nogap 94864 617 g (by norm_num) (by norm_num)
        ⟨309, 2, by norm_num, by norm_num, by norm_num⟩
        (oma_aux_a387890_none 94864 617 (by norm_num) (by norm_num)
          (fun m hm1 hm2 hd => by omega)) hg
    · omega
    · exact oma_aux_a387890_nogap 96100 621 g (by norm_num) (by norm_num)
        ⟨311, 2, by norm_num, by norm_num, by norm_num⟩
        (oma_aux_a387890_none 96100 621 (by norm_num) (by norm_num)
          (fun m hm1 hm2 hd => by omega)) hg
    · omega
    · omega
    · omega
