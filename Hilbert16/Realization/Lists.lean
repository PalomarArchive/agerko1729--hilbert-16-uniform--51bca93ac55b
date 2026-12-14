module

public import Hilbert16.Realization.Zones

@[expose] public section

/-! Costs surviving at one level of a glued tree. A cutoff at the
current level may reach the side. At faster levels the support must
keep the inverse-rate margin of an earlier junction. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}

variable {O O' : Set ℂ} {S T : Terms ℂ} {F G : ℂ → ℂ} {W : ℝ}

inductive Allowed (i : Fin (n+1)) (ε : ℝ) (z : ℂ) : ℝ → Prop
  | junction (k) (inner : i < k) (sector : z ∈ D.sector k) (collar : D.margin k z ≤ 1) :
      Allowed i ε z (L.junctionWeight a b k z.re)
  | cutoff (k r : Fin (n+1)) (s : Option (Fin (n+1))) (inner : i ≤ k) (sector : z ∈ D.sector k)
      (dep : L.dep r) (order : k < r) (lead : L.child r ≤ k) (secondary : ∀ m ∈ s, m ≤ k)
      (buffer : ∃ t ∈ Icc 2 U, 0 ≤ (L.sideFn a b k A t z).re)
      (margin : i < k → ε ≤ D.margin k z) :
      Allowed i ε z (L.cutoffWeight a b r s z)

def Shape (i : Fin (n+1)) (ε : ℝ) (O : Set ℂ) (S : Terms ℂ) : Prop :=
  ∀ᶠ z in far O, ∀ t ∈ S, z ∈ t.support → D.Allowed i ε z (t.cost z)

variable {D}

lemma Allowed.shift (h : D.Allowed i ε z W) (hj : j ≤ i) (he : δ ≤ ε)
    (hm : j < i → δ ≤ D.margin i z) : D.Allowed j δ z W := by
  cases h with
  | junction k hk hs hc => exact .junction k (hj.trans_lt hk) hs hc
  | cutoff k r s hk hs hd ho hl hr hb hh =>
    refine .cutoff k r s (hj.trans hk) hs hd ho hl hr hb fun ht => ?_
    rcases hk.eq_or_lt with rfl | hk
    · exact hm ht
    · exact he.trans (hh hk)

lemma Allowed.form (hi : i ≠ 0) (h : D.Allowed (prev i) ε z W) :
    ∃ k X, prev i ≤ k ∧ z ∈ D.sector k ∧ L.DefectForm a b A U ε 1 i k z X W := by
  cases h with
  | junction k hk hs hc =>
    exact ⟨k,_,hk.le,hs,.junction (le_of_not_gt fun h => hk.not_ge (le_prev h)) hc⟩
  | cutoff k r s hk hs hd ho hl hr hb hh =>
    exact ⟨k,_,hk,hs,.cutoff r s hd ho hl hr hb (fun h => hh ((prev_lt hi).trans_le h))⟩

lemma Allowed.last (h : D.Allowed (Fin.last n) ε z W) : False := by
  cases h with
  | junction k hk => exact hk.not_ge (Fin.le_last _)
  | cutoff k r s hk _ _ ho => exact (hk.trans_lt ho).not_ge (Fin.le_last _)

lemma Shape.list (h : D.Shape (prev i) ε O S) (hi : i ≠ 0) (B' : ℝ) :
    L.DefectList a b A B' 2 U ε 1 i O S := by
  intro t ht
  refine eventually_inf_principal.mpr ?_
  filter_upwards [h,(far_re O).eventually_ge_atTop (-B')] with z hz hu hs
  obtain ⟨k,X,hk,hz,hf⟩ := Allowed.form hi (hz _ ht hs)
  exact ⟨k,X,hk,⟨hu,hz.2⟩,hf⟩

lemma exists_prev (hi : i ≠ Fin.last n) : ∃ j ≠ 0, prev j = i := by
  have ht := lt_of_le_of_ne (Fin.le_last i) hi
  change i.val < n at ht
  exact ⟨⟨i.val+1,by omega⟩,by simp,Fin.ext (by simp [prev])⟩

lemma Shape.exponential (h : D.Shape i ε O S) (he : ε ∈ Ioc (0:ℝ) 1) :
    Exponential O S (1/2) 1 := by
  by_cases ht : i = Fin.last n
  · subst i
    exact fun t hT => eventually_inf_principal.mpr (h.mono fun z hz hs => (hz _ hT hs).last.elim)
  obtain ⟨j,hj,rfl⟩ := exists_prev ht
  obtain ⟨B',_,H⟩ := D.adjusted hj he
  obtain ⟨K,Q⟩ := D.request he.1 1
  exact (h.list hj B').exponential H Q

lemma Shape.grows (h : D.Shape i ε O S) (he : ε ∈ Ioc (0:ℝ) 1) : Grows (far O) S :=
  (h.exponential he).grows (by norm_num) one_pos

lemma Shape.cofactor (h : D.Shape i ε O S) (he : ε ∈ Ioc (0:ℝ) 1) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ᶠ z in far O, ‖G z‖ ≤ Real.exp (C * L.reScale a b i z)) : Cofactor (far O) S G := by
  by_cases ht : i = Fin.last n
  · subst i
    exact fun t hT _ _ => ⟨0,eventually_inf_principal.mpr (h.mono fun z hz hs => (hz _ hT hs).last.elim)⟩
  obtain ⟨j,hj,rfl⟩ := exists_prev ht
  obtain ⟨B',_,H⟩ := D.adjusted hj he
  obtain ⟨K,Q⟩ := D.request he.1 1
  refine (h.list hj B').cofactor H Q hc fun t _ => ?_
  refine eventually_inf_principal.mpr ?_
  filter_upwards [hb,(far_re O).eventually_ge_atTop (-B)] with z hz hu _
  exact hz.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by
    linarith [(D.rates (prev j) _ hu).large]) hc))

end Hilbert16.Flags.Layout.TestPath
