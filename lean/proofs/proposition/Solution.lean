import Mathlib
import Target

private def s84DD_int (x : Fin 3) (y : Fin 4) (a b : Option Bool) : ℤ :=
  let ai : Fin 3 := match a with | some false => 0 | some true => 1 | none => 2
  let bi : Fin 3 := match b with | some false => 0 | some true => 1 | none => 2
  let row : Fin 3 → ℤ :=
    match x.val, y.val, ai.val with
    | 0, 0, 0 => ![1, -7, -7]
    | 0, 0, 1 => ![-7, -1, -7]
    | 0, 0, 2 => ![1, -7, -7]
    | 0, 1, 0 => ![1, -7, -5]
    | 0, 1, 1 => ![-7, -1, -7]
    | 0, 1, 2 => ![1, -7, -5]
    | 0, 2, 0 => ![-3, -7, -7]
    | 0, 2, 1 => ![-7, 3, -7]
    | 0, 2, 2 => ![-3, -7, -7]
    | 0, 3, 0 => ![7, -7, 5]
    | 0, 3, 1 => ![-7, -1, -7]
    | 0, 3, 2 => ![7, -7, 5]
    | 1, 0, 0 => ![1, -7, -1]
    | 1, 0, 1 => ![-7, 7, 7]
    | 1, 0, 2 => ![-7, -1, -1]
    | 1, 1, 0 => ![-7, 1, -7]
    | 1, 1, 1 => ![7, -7, 1]
    | 1, 1, 2 => ![7, 1, 1]
    | 1, 2, 0 => ![7, -7, 3]
    | 1, 2, 1 => ![-7, 3, -7]
    | 1, 2, 2 => ![7, 7, 7]
    | 1, 3, 0 => ![-7, 7, -3]
    | 1, 3, 1 => ![-1, -7, 1]
    | 1, 3, 2 => ![-7, -3, -3]
    | 2, 0, 0 => ![5, -7, -1]
    | 2, 0, 1 => ![-7, 3, 3]
    | 2, 0, 2 => ![5, 7, 7]
    | 2, 1, 0 => ![-3, -7, 3]
    | 2, 1, 1 => ![-7, 7, 5]
    | 2, 1, 2 => ![-5, 1, 7]
    | 2, 2, 0 => ![-7, 1, 1]
    | 2, 2, 1 => ![-1, -7, 3]
    | 2, 2, 2 => ![-1, -7, 3]
    | 2, 3, 0 => ![-7, 5, -7]
    | 2, 3, 1 => ![1, -7, -1]
    | 2, 3, 2 => ![-5, -5, -7]
    | _, _, _ => ![0, 0, 0]
  row bi

private def optVal (k : Fin 3) : Option Bool :=
  match k.val with
  | 0 => some false
  | 1 => some true
  | _ => none

private def maxBobCol (f0 f1 f2 : Option Bool) (y : Fin 4) : ℤ :=
  let col (b : Option Bool) : ℤ :=
    s84DD_int 0 y f0 b + s84DD_int 1 y f1 b + s84DD_int 2 y f2 b
  max (col (some false)) (max (col (some true)) (col none))

private lemma maxBobCol_sum_le_zero :
    ∀ a0 a1 a2 : Fin 3,
      maxBobCol (optVal a0) (optVal a1) (optVal a2) 0 +
      maxBobCol (optVal a0) (optVal a1) (optVal a2) 1 +
      maxBobCol (optVal a0) (optVal a1) (optVal a2) 2 +
      maxBobCol (optVal a0) (optVal a1) (optVal a2) 3 ≤ 0 := by
  decide

private lemma col_le_maxBobCol (f0 f1 f2 : Option Bool) (y : Fin 4) (b : Option Bool) :
    s84DD_int 0 y f0 b + s84DD_int 1 y f1 b + s84DD_int 2 y f2 b ≤ maxBobCol f0 f1 f2 y := by
  cases b with
  | none => exact le_trans (le_max_right _ _) (le_max_right _ _)
  | some b =>
    cases b with
    | false => exact le_max_left _ _
    | true => exact le_trans (le_max_left _ _) (le_max_right _ _)

private lemma optVal_surj (a : Option Bool) : ∃ k : Fin 3, optVal k = a := by
  cases a with
  | none => exact ⟨2, rfl⟩
  | some b =>
    cases b with
    | false => exact ⟨0, rfl⟩
    | true => exact ⟨1, rfl⟩

private lemma local_bound_int (f : Fin 3 → Option Bool) (g : Fin 4 → Option Bool) :
    Finset.univ.sum (fun x : Fin 3 =>
      Finset.univ.sum (fun y : Fin 4 => s84DD_int x y (f x) (g y))) ≤ 0 := by
  rcases optVal_surj (f 0) with ⟨a0, h0⟩
  rcases optVal_surj (f 1) with ⟨a1, h1⟩
  rcases optVal_surj (f 2) with ⟨a2, h2⟩
  have hsum := maxBobCol_sum_le_zero a0 a1 a2
  rw [h0, h1, h2] at hsum
  have c0 := col_le_maxBobCol (f 0) (f 1) (f 2) 0 (g 0)
  have c1 := col_le_maxBobCol (f 0) (f 1) (f 2) 1 (g 1)
  have c2 := col_le_maxBobCol (f 0) (f 1) (f 2) 2 (g 2)
  have c3 := col_le_maxBobCol (f 0) (f 1) (f 2) 3 (g 3)
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]
  omega

private def w2 (x : Fin 3) (y : Fin 4) (a b : Option Bool) : ℤ :=
  match a, b with
  | some aBit, some bBit =>
    if (if aBit = bBit then (0 : ℕ) else 1) =
        ((x.val % 2) * (y.val % 2) + (x.val / 2) * (y.val / 2)) % 2
    then 1 else 0
  | none, some _ => -1
  | some _, none => -1
  | none, none => 2

private def w1 (a b : Option Bool) : ℤ :=
  match a, b with
  | some _, some _ => 0
  | none, some _ => 1
  | some _, none => 1
  | none, none => -4

private def w0 (a b : Option Bool) : ℤ :=
  match a, b with
  | none, none => 1
  | _, _ => 0

private lemma sum_w2 :
    Finset.univ.sum (fun x : Fin 3 =>
      Finset.univ.sum (fun y : Fin 4 =>
        Finset.univ.sum (fun a : Option Bool =>
          Finset.univ.sum (fun b : Option Bool =>
            s84DD_int x y a b * w2 x y a b)))) = 126 := by
  decide

private lemma sum_w1 :
    Finset.univ.sum (fun x : Fin 3 =>
      Finset.univ.sum (fun y : Fin 4 =>
        Finset.univ.sum (fun a : Option Bool =>
          Finset.univ.sum (fun b : Option Bool =>
            s84DD_int x y a b * w1 a b)))) = -70 := by
  decide

private lemma sum_w0 :
    Finset.univ.sum (fun x : Fin 3 =>
      Finset.univ.sum (fun y : Fin 4 =>
        Finset.univ.sum (fun a : Option Bool =>
          Finset.univ.sum (fun b : Option Bool =>
            s84DD_int x y a b * w0 a b)))) = 0 := by
  decide

private lemma s84DD_merged :
    ∀ (y : Fin 4) (b : Option Bool),
      s84DD_int 0 y none b = s84DD_int 0 y (some false) b := by
  decide

private lemma lossy_decomp (η : ℝ) (x : Fin 3) (y : Fin 4) (a b : Option Bool) :
    (match a, b with
      | some aBit, some bBit =>
        if (if aBit = bBit then (0 : ℕ) else 1) =
            ((x.val % 2) * (y.val % 2) + (x.val / 2) * (y.val / 2)) % 2
        then η ^ 2 / 2 else 0
      | none, some _ => η * (1 - η) / 2
      | some _, none => η * (1 - η) / 2
      | none, none => (1 - η) ^ 2) =
    (w2 x y a b : ℝ) * (η ^ 2 / 2) + (w1 a b : ℝ) * (η / 2) + (w0 a b : ℝ) := by
  cases a with
  | none =>
    cases b with
    | none => simp [w2, w1, w0]; ring
    | some bBit => simp [w2, w1, w0]; ring
  | some aBit =>
    cases b with
    | none => simp [w2, w1, w0]; ring
    | some bBit =>
      simp only [w2, w1, w0, Int.cast_zero, zero_mul, add_zero]
      split_ifs <;> simp

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro htarget
  have hres := htarget (fun x y a b => (s84DD_int x y a b : ℝ)) 0
  have hloc : ∀ (f : Fin 3 → Option Bool) (g : Fin 4 → Option Bool),
      Finset.univ.sum (fun x : Fin 3 =>
        Finset.univ.sum (fun y : Fin 4 => (s84DD_int x y (f x) (g y) : ℝ))) ≤ 0 := by
    intro f g
    have hi := local_bound_int f g
    exact_mod_cast hi
  have hviol : ∀ η : ℝ, 5 / 9 < η → η ≤ 1 →
      (0 : ℝ) < Finset.univ.sum (fun x : Fin 3 =>
        Finset.univ.sum (fun y : Fin 4 =>
          Finset.univ.sum (fun a : Option Bool =>
            Finset.univ.sum (fun b : Option Bool =>
              (s84DD_int x y a b : ℝ) *
                (match a, b with
                | some aBit, some bBit =>
                  if (if aBit = bBit then (0 : ℕ) else 1) =
                      ((x.val % 2) * (y.val % 2) + (x.val / 2) * (y.val / 2)) % 2
                  then η ^ 2 / 2 else 0
                | none, some _ => η * (1 - η) / 2
                | some _, none => η * (1 - η) / 2
                | none, none => (1 - η) ^ 2))))) := by
    intro η hη _
    have hstep :
        Finset.univ.sum (fun x : Fin 3 =>
          Finset.univ.sum (fun y : Fin 4 =>
            Finset.univ.sum (fun a : Option Bool =>
              Finset.univ.sum (fun b : Option Bool =>
                (s84DD_int x y a b : ℝ) *
                  (match a, b with
                  | some aBit, some bBit =>
                    if (if aBit = bBit then (0 : ℕ) else 1) =
                        ((x.val % 2) * (y.val % 2) + (x.val / 2) * (y.val / 2)) % 2
                    then η ^ 2 / 2 else 0
                  | none, some _ => η * (1 - η) / 2
                  | some _, none => η * (1 - η) / 2
                  | none, none => (1 - η) ^ 2))))) =
        ((Finset.univ.sum (fun x : Fin 3 =>
          Finset.univ.sum (fun y : Fin 4 =>
            Finset.univ.sum (fun a : Option Bool =>
              Finset.univ.sum (fun b : Option Bool =>
                s84DD_int x y a b * w2 x y a b)))) : ℤ) : ℝ) * (η ^ 2 / 2) +
        ((Finset.univ.sum (fun x : Fin 3 =>
          Finset.univ.sum (fun y : Fin 4 =>
            Finset.univ.sum (fun a : Option Bool =>
              Finset.univ.sum (fun b : Option Bool =>
                s84DD_int x y a b * w1 a b)))) : ℤ) : ℝ) * (η / 2) +
        ((Finset.univ.sum (fun x : Fin 3 =>
          Finset.univ.sum (fun y : Fin 4 =>
            Finset.univ.sum (fun a : Option Bool =>
              Finset.univ.sum (fun b : Option Bool =>
                s84DD_int x y a b * w0 a b)))) : ℤ) : ℝ) := by
      simp_rw [lossy_decomp, mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
      push_cast
      rfl
    rw [hstep, sum_w2, sum_w1, sum_w0]
    push_cast
    nlinarith
  have ⟨hA, _⟩ := hres hloc hviol
  rcases hA 0 false with ⟨y, b, hne⟩
  exact hne (congrArg (Int.cast : ℤ → ℝ) (s84DD_merged y b))
