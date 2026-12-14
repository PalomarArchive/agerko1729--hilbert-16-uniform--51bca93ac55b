module

public import Hilbert16.Transfer.One.Factors

@[expose] public section

/-! Extend a descending exponent by zero at the faster
indices. A dormant generator keeps exactly the same buffer
condition on passing to the next level. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Filter Topology Generated
variable {q n : ℕ} {i j : Fin (n+1)} {c : Fin (n+1) → ℝ}

def extend (_h : q ≤ n+1) (e : Exponent q) (i : Fin (n+1)) :=
  if hi : i.val < q then ofLex e (Fin.rev ⟨i.val,hi⟩) else 0

lemma extend_down (h : q ≤ n+1) (e : Exponent q) (u : Fin q) :
    extend h e (down h u) = ofLex e u := by
  have hu : (down h u).val < q := u.rev.isLt
  rw [extend,dite_eq_left hu]
  change ofLex e (u.rev.rev) = _
  rw [Fin.rev_rev]

lemma extend_le (h : q+1 ≤ n+1) (e : Exponent (q+1)) (hj : extend h e j ≠ 0) : j ≤ top h := by
  by_contra! hn
  have ht : ¬ j.val < q+1 := by change q < j.val at hn; omega
  exact hj (dite_eq_right ht)

lemma extend_head (h : q+1 ≤ n+1) {e : Exponent (q+1)} (he : 0 < e) :
    ∃ j ≤ top h, Head (extend h e) j := by
  obtain ⟨u,hu,hp⟩ := he
  refine ⟨down h u,down_le _ _,by rw [extend_down]; exact hp,fun j hj => ?_⟩
  by_cases hj' : j ≤ top h
  · obtain ⟨v,rfl⟩ := down_exists h hj'
    rw [extend_down]
    have hv : v < u := by simp only [Fin.lt_def,down_val] at hj; omega
    exact (hu _ hv).symm
  exact by_contra fun hn => hj' (extend_le h e hn)

lemma extend_tail (h : q+1 ≤ n+1) {e : Exponent (q+1)} (he : Exponent.head e = 0) :
    extend ((Nat.le_succ _).trans h) (Exponent.tail e) = extend h e := by
  funext j
  by_cases hj : j ≤ top h
  · obtain ⟨u,rfl⟩ := down_exists h hj
    rw [extend_down]
    cases u using Fin.cases with
    | zero =>
      have hn : ¬ (down h 0).val < q := by rw [down_zero]; exact lt_irrefl _
      rw [extend,dite_eq_right hn]
      exact he.symm
    | succ u => rw [down_succ,extend_down]; rfl
  have ht : ¬ j.val < q+1 := by change ¬ j.val ≤ q at hj; omega
  simp [extend,ht,show ¬ j.val < q by omega]

lemma extend_exponent (hc : ∀ j, c j ≠ 0 → j ≤ i) : extend i.isLt (exponent i c) = c := by
  funext j
  by_cases h : j ≤ i
  · obtain ⟨u,rfl⟩ := down_exists i.isLt h
    rw [extend_down]; rfl
  have ht : c j = 0 := by_contra fun hn => h (hc j hn)
  have hj : ¬ j.val < i.val+1 := by omega
  simp [extend,hj,ht]

end Hilbert16.Flags.Layout

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


open Generated
variable {q : ℕ}

lemma extend_charge (h : q+1 ≤ n+1) (e : Exponent (q+1)) (x) :
    charge (T.stack h) e x = T.layer (extend h e) Finset.univ x := by
  have ht : exponent (top h) (extend h e) = e := funext (extend_down h e)
  have hs := T.charge_eq (extend h e) (top h) x
  rw [ht,T.layer_cut (fun _ hx => extend_le h e hx)] at hs
  exact hs

lemma extend_character (h : q+1 ≤ n+1) (e : Exponent (q+1)) :
    character (T.stack h) (.ofAdd e) = Expansion.weight (T.layer (extend h e) Finset.univ) (-1) := by
  funext x
  change Complex.exp (-charge _ e x) = _
  simp [Expansion.weight,T.extend_charge]

lemma character_regular (T : L.Moving m A B U p) (h : q+1 ≤ n+1) (hA : 0 < A) (e : Exponent (q+1)) (k) :
    T.Regular (top h) k (T.zone (top h)) (character (T.stack h) (.ofAdd e)) := by
  rw [T.extend_character,← add_zero (T.layer _ _)]
  exact T.charge_regular _ hA (fun _ _ hx => extend_le h e hx)
    (Eventually.of_forall fun _ => analyticAt_const) (M := 0) (Eventually.of_forall fun _ => by simp) _

lemma character_hol (T : L.Moving m A B U p) (h : q+1 ≤ n+1) (e : Exponent (q+1)) (k) :
    ∀ᶠ x in T.points k (T.zone (top h)),
      AnalyticAt ℂ (sectionAt x.1 (character (T.stack h) (.ofAdd e))) x.2 := by
  rw [T.extend_character]
  filter_upwards [(T.layer_hol _ Finset.univ (fun _ _ hx => extend_le h e hx) k).filter_mono
    (T.sectors k _)] with x hx
  exact (analyticAt_const.mul hx).cexp

theorem character_small [m.NeBot] (h : q+1 ≤ n+1) (hA : 0 < A) {e : Exponent (q+1)}
    (he : 0 < e) (hb : Buffers A (extend h e)) (k) :
    Tendsto (character (T.stack h) (.ofAdd e)) (T.points k (T.zone (top h))) (𝓝 0) := by
  obtain ⟨j,hj,ht⟩ := extend_head h he
  have hs := (T.layer_large (G := 0) (C := 0) (k := k) _ hA ht hb (Eventually.of_forall fun _ => by simp)).mono_left
    (T.zone_le hj k)
  simp only [Pi.zero_apply,add_zero] at hs
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  rw [T.extend_character]
  simp only [Expansion.norm_weight,neg_one_mul]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hs)

end Hilbert16.Flags.Layout.Moving
