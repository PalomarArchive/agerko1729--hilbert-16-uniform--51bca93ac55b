module

public import Hilbert16.Flags.SpanSamples
public import Hilbert16.Flags.Zone.Motion
public import Hilbert16.Flags.FrozenAt
public import Hilbert16.Gluing.Isolation

@[expose] public section

/-! The represented coordinates up to the active scale grow
subexponentially relative to its real part. -/

noncomputable section
open Function Set Filter Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Expansion Complexify
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m e : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {A B C M U p : ℝ} {i j : Fin (n+1)}
  (P : L.TargetFamily m B (Y:=Y))

structure CoordinateBudget (e : Filter β) (i : Fin (n+1)) : Prop where
  large : ∀ j ≤ i, Tendsto (height j ∘ P.point) e atTop
  growth : ∀ j ≤ i, Subexponential e (height i ∘ P.point) (fun x => (P.point x).1 j)

variable {P}
lemma CoordinateBudget.bot : P.CoordinateBudget ⊥ i :=
  ⟨fun _ _ => tendsto_bot,fun _ _ _ _ => ⟨0,by simp⟩⟩

lemma CoordinateBudget.mono {s} (h : P.CoordinateBudget e i) (he : s ≤ e) : P.CoordinateBudget s i := by
  refine ⟨fun j hj => (h.large j hj).mono_left he,fun j hj c hc => ?_⟩
  obtain ⟨C,hC⟩ := h.growth j hj c hc
  exact ⟨C,hC.filter_mono he⟩

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {k : ℕ}

lemma Tested.coordinateBudget [m.NeBot] (T : P.Tested bg J K k A U p) (hA : 0 < A)
    (he : e ≤ m) (ht : Tendsto P.select e (T.family.points k (T.family.zone i))) :
    P.CoordinateBudget e i := by
  let X := T.family
  have hsame := T.same_point.filter_mono he
  change ∀ᶠ x in e,T.family.point T.line (P.select x) = P.point x at hsame
  refine ⟨fun j hj => tendsto_atTop.mpr fun c => ?_, fun j hj c hc => ?_⟩
  · filter_upwards [ht.eventually ((X.re_large j k).mono_left (X.zone_le hj k) |>.eventually_ge_atTop c),hsame] with x hx he
    rw [comp_apply,← he]
    exact hx
  let b := 1+1/A
  have hb : 0 < b := by unfold b;positivity
  refine ⟨0,?_⟩
  filter_upwards [ht.eventually (X.re_buffer hA hj k),hsame,
    ht.eventually ((X.log_small j k (div_pos hc hb)).filter_mono (X.zone_le hj k))] with x hx he hh
  rw [comp_apply,← he]
  change ‖Complex.exp (X.logScale j (P.select x))‖ ≤ Real.exp (0-(-c)*X.re i (P.select x))
  rw [Complex.norm_exp,Real.exp_le_exp,neg_mul,zero_sub,neg_neg]
  calc
    _ ≤ c/b * X.re j (P.select x) := hh
    _ ≤ c/b * (b * X.re i (P.select x)) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx) (div_pos hc hb).le
    _ = _ := by rw [← mul_assoc,div_mul_cancel₀ _ hb.ne']

variable {P : L.TargetFamily m B (Y:=ι → ℂ)} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} [l.NeBot] (h : P.TargetJets bg Q)
  (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p)
include h ht hg hs hM hA hp

lemma TargetJets.budget_zone
    (hz : ∀ᶠ x in m,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i) :
    P.CoordinateBudget m i := by
  rcases m.eq_or_neBot with hm|hm
  · exact CoordinateBudget.bot.mono hm.le
  obtain ⟨_,T,_⟩ := h.fixedTest ht hg hs hM hA univ_mem 0 hp
  exact T.coordinateBudget (by linarith [hM.large]) le_rfl (T.zone i hz)

lemma TargetJets.budget_part {δ : ℝ} (he : δ ∈ Ioc (0:ℝ) 1) (i : Fin (n+1)) :
    P.CoordinateBudget (P.part A p i δ) i := by
  rcases m.eq_or_neBot with hm|hm
  · exact CoordinateBudget.bot.mono (inf_le_left.trans hm.le)
  obtain ⟨_,T,_⟩ := h.fixedTest ht hg hs hM hA univ_mem 0 hp
  exact T.coordinateBudget (by linarith [hM.large]) inf_le_left ((T.part i he).mono_right (T.family.active_zone i δ 0))

end Hilbert16.Flags.Layout.TargetFamily
