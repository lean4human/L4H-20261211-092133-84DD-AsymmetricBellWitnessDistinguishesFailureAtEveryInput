import Mathlib

def wishpool_target_prop : Prop :=
  let bitDot : Fin 3 → Fin 4 → ℕ := fun x y =>
    ((x.val % 2) * (y.val % 2) + (x.val / 2) * (y.val / 2)) % 2
  let lossyBox : ℝ → Fin 3 → Fin 4 → Option Bool → Option Bool → ℝ :=
    fun η x y a b =>
      match a, b with
      | some aBit, some bBit =>
        if (if aBit = bBit then (0 : ℕ) else 1) = bitDot x y then η ^ 2 / 2 else 0
      | none, some _ => η * (1 - η) / 2
      | some _, none => η * (1 - η) / 2
      | none, none => (1 - η) ^ 2
  ∀ (s : Fin 3 → Fin 4 → Option Bool → Option Bool → ℝ) (k : ℝ),
    (∀ (f : Fin 3 → Option Bool) (g : Fin 4 → Option Bool),
      Finset.univ.sum (fun x : Fin 3 =>
        Finset.univ.sum (fun y : Fin 4 => s x y (f x) (g y))) ≤ k) →
    (∀ η : ℝ, 5 / 9 < η → η ≤ 1 →
      k < Finset.univ.sum (fun x : Fin 3 =>
        Finset.univ.sum (fun y : Fin 4 =>
          Finset.univ.sum (fun a : Option Bool =>
            Finset.univ.sum (fun b : Option Bool => s x y a b * lossyBox η x y a b))))) →
    (∀ (x : Fin 3) (a : Bool), ∃ (y : Fin 4) (b : Option Bool),
      s x y none b ≠ s x y (some a) b) ∧
    (∀ (y : Fin 4) (b : Bool), ∃ (x : Fin 3) (a : Option Bool),
      s x y a none ≠ s x y a (some b))
