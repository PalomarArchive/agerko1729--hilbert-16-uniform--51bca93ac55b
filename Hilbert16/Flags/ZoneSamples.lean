module

public import Hilbert16.Flags.ZoneInputs

@[expose] public section

/-! Taylor error and value estimates on independent
trial families up to a fixed widened side. -/

noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer Gaussian
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  (L : Layout f l n) {B C A p : ℝ} (y : ι → ℝ) (bg : Fin (n+1) → (ι → ℂ) → ℂ)

open DiscEstimate
def TestedJets (A : ℝ) (F : Point n (ι → ℂ) → ℂ) (g : (ι → ℂ) → ℂ) :=
  ∀ {β : Type} {m : Filter β} {d : ℕ} {B C p : ℝ}
    (P : L.TargetFamily m B (Y := ι → ℂ)) {Q : β → Gaussian.Request ι d},P.BufferedZone A y bg Q C p →
      ∀ N : ℕ,∀ ε > 0,∀ᶠ x in m,TinyJet (L.onPath bg F (P.anchor x) ((Q x).path y 1 0)-g ∘ (Q x).path y 1 0) N ε (P.place x)

variable {L y bg} {F : Point n (ι → ℂ) → ℂ} {g : (ι → ℂ) → ℂ}
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
include hg hs in
theorem ZoneJets.tested [l.NeBot] (h : L.ZoneJets bg (lift y) F g) : ∀ᶠ A in atTop,L.TestedJets y bg A F g := by
  obtain ⟨J,hj,s,hh⟩ := h
  obtain ⟨M,hM⟩ := L.exists_fixed
  filter_upwards [hh,eventually_ge_atTop M] with A hh hA β m d B C p P Q hP N ε he
  rcases m.eq_or_neBot with hm|hm
  · simp [hm]
  obtain ⟨_,U,hU⟩ := hP.testing hg hs hM hA hj (s+1)
  let T := U.family
  let φ := fun x => (Q x).path y 1 0
  let G := fun x : β × ℂ => (L.onPath bg F (P.anchor x.1) (φ x.1)-g ∘ φ x.1) x.2
  have hg : T.eval U.line F - g ∘ U.line =ᶠ[T.points 0 (T.zone (Fin.last n))] G := by
    filter_upwards [U.inputs.background.filter_mono (T.zone_le (Fin.zero_le _) 0),(T.anchor _ _).eventually U.same] with x hb hu
    have hd : T.point U.line x = L.jointPoint bg (T.a x.1) (x.2,U.line x) :=
      Prod.ext (funext fun i => congrArg Complex.exp (L.jointPath_at hb i).symm) rfl
    change F (T.point U.line x)-g (U.line x) = _
    rw [hd,hu.1,hU];rfl
  have hd := (hh T U.inputs N ε he).filter_mono (T.later (Nat.le_succ s))
  exact (U.zone _ hP.zone).eventually (Moving.transfer_zone_jet hg (by omega) hd)

theorem TestedJets.limit (h : L.TestedJets y bg A F g) (ha : ContinuousAt g (lift y)) :
    Tendsto F (L.zoneFilter y bg A) (𝓝 (g (lift y))) := by
  have ht : Tendsto (F-g ∘ Prod.snd) (L.zoneFilter y bg A) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he β m _ d B C p P Q hP => ?_
    filter_upwards [h P hP 0 _ (half_pos he),hP.jets.reach,hP.recedes.accurate,hP.jets.place,hP.jets.target]
      with x hx hh hc hp ht
    have hu := hx.taylor
    have hv : (Q x).path y 1 0 (P.place x) = P.ord x := by rw [← hp,(Q x).hits _ _ one_ne_zero hc,ht]
    simp only [poly,Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,mul_one,Pi.sub_apply,onPath,comp_apply,hv,← hh.point] at hu
    change dist (F (P.point x)-g (P.ord x)) 0 < ε
    rw [dist_zero_right]
    exact hu.trans_lt (half_lt_self he)
  simpa only [Pi.sub_apply,sub_add_cancel,zero_add] using ht.add (ha.tendsto.comp (L.zone_ordinary y bg A))

end Hilbert16.Flags.Layout


