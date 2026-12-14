module

public import Hilbert16.Flags.Zone.Junction

@[expose] public section

/-! Lower bound for an earlier cutoff at an attained sample. -/

noncomputable section
open Function Set Filter Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m e : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {A B C M U p : ℝ} {i : Fin (n+1)}
  (P : L.TargetFamily m B (Y:=Y))

def EarlierCost (e : Filter β) (i : Fin (n+1)) :=
  ∃ C > 0, ∀ᶠ x in e, ∀ j s,i ≤ j → L.dep j → L.child j < i → (∀ t ∈ s,t < i) →
    ‖(P.point x).1 i‖ / P.speed i x ≤ C*compensated j s (P.point x)

variable {P}
lemma EarlierCost.bot : P.EarlierCost ⊥ i := ⟨1,one_pos,by simp⟩

lemma EarlierCost.mono {s} (h : P.EarlierCost e i) (he : s ≤ e) : P.EarlierCost s i :=
  let ⟨C,hC,h⟩ := h
  ⟨C,hC,h.filter_mono he⟩

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {k : ℕ}

lemma Tested.earlierCost [m.NeBot] (T : P.Tested bg J K k A U p)
    (he : e ≤ m) (ht : Tendsto P.select e (T.family.points k (T.family.sector i))) :
    P.EarlierCost e i := by
  by_cases hi : i = 0
  · subst i
    exact ⟨1,one_pos,.of_forall fun _ _ _ _ _ hh => (not_lt_of_ge (Fin.zero_le _) hh).elim⟩
  let X := T.family
  obtain ⟨F,hF,h⟩ := X.earlier_cutoff T.line hi k
  refine ⟨Real.exp 1*F,by positivity,?_⟩
  filter_upwards [ht.eventually h,ht.eventually (X.log_error i k),ht.eventually (X.here k _),
    T.same_point.filter_mono he,T.same.filter_mono he] with x h hh hz he ha j s hij hj hc hs
  have hu := h _ _ hij hj hc hs
  let D := X.D x
  let z := P.select x
  have hr := Matches.rates ha.2.1 D hz.1.1 i
  have hk : 0 < L.rate (X.a x) (X.b x) i (P.place x).re := D.rate_pos i hz.1.1
  have ht : L.rate (X.a x) (X.b x) i (P.place x).re = P.speed i x :=
    hr.trans (congrArg (fun a => L.rate a (P.background x) i (P.place x).re) ha.1)
  have hb : ‖X.Z i z‖ ≤ Real.exp 1 * Real.exp (X.val i z) := by
    change ‖Complex.exp (X.logScale i z)‖ ≤ _
    rw [Complex.norm_exp,← Real.exp_add,Real.exp_le_exp]
    exact sub_le_iff_le_add.mp (abs_le.mp hh).2
  change X.point T.line z = P.point x at he
  rw [← he,← ht]
  change ‖X.Z i z‖ / _ ≤ _
  calc
    _ ≤ Real.exp 1 * X.V i z := (div_le_div_of_nonneg_right hb hk.le).trans_eq (mul_div_assoc ..)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans_eq (mul_assoc ..).symm

variable {P : L.TargetFamily m B (Y:=ι → ℂ)} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} [l.NeBot] (h : P.TargetJets bg Q)
  (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p)
include h ht hg hs hM hA hp

lemma TargetJets.earlier_zone
    (hz : ∀ᶠ x in m,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i) :
    P.EarlierCost m i := by
  rcases m.eq_or_neBot with hm|hm
  · exact EarlierCost.bot.mono hm.le
  obtain ⟨_,T,_⟩ := h.fixedTest ht hg hs hM hA univ_mem 0 hp
  exact T.earlierCost le_rfl ((T.zone i hz).mono_right (T.family.sectors 0 i))

lemma TargetJets.earlier_part {δ : ℝ} (he : δ ∈ Ioc (0:ℝ) 1) (i : Fin (n+1)) :
    P.EarlierCost (P.part A p i δ) i := by
  rcases m.eq_or_neBot with hm|hm
  · exact EarlierCost.bot.mono (inf_le_left.trans hm.le)
  obtain ⟨_,T,_⟩ := h.fixedTest ht hg hs hM hA univ_mem 0 hp
  exact T.earlierCost inf_le_left ((T.part i he).mono_right ((T.family.active_zone i δ 0).trans (T.family.sectors 0 i)))

end Hilbert16.Flags.Layout.TargetFamily
