module

public import Hilbert16.Flags.TargetProfile

@[expose] public section

/-! On receding prescribed tests the regular ordinary
profile contributes only its value at the center. -/

noncomputable section
open Function Filter Set Topology Metric
open scoped ComplexConjugate
namespace Hilbert16.Flags.DiscEstimate
variable {f g : ℂ → ℂ} {N : ℕ} {z : ℂ} {ε δ : ℝ}

lemma TinyJet.add (h : TinyJet f N ε z) (k : TinyJet g N δ z) : TinyJet (f+g) N (ε+δ) z := by
  have hh (j : ℕ) : iteratedDeriv j (f+g) (z.re:ℂ) = iteratedDeriv j f (z.re:ℂ)+iteratedDeriv j g (z.re:ℂ) :=
    iteratedDeriv_add h.analytic.contDiffAt k.analytic.contDiffAt
  refine ⟨h.analytic.add k.analytic,fun j hj => ?_,?_⟩
  · rw [hh,add_div]
    exact (norm_add_le _ _).trans (add_le_add (h.coeff _ hj) (k.coeff _ hj))
  have he : poly (f+g) z.re N z = poly f z.re N z + poly g z.re N z := by
    simp only [poly,hh,add_div,mul_add,Finset.sum_add_distrib]
  rw [Pi.add_apply,he,add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add h.taylor k.taylor)

lemma TinyJet.vanishing (h : TinyJet f N ε z) (he : ∀ j < N,iteratedDeriv j f (z.re:ℂ) = 0) :
    ‖f z‖ ≤ ε*|z.im|^N := by
  have ht : poly f z.re N z = 0 := Finset.sum_eq_zero fun j hj => by simp [he j (Finset.mem_range.mp hj)]
  simpa only [ht,sub_zero] using h.taylor

end Hilbert16.Flags.DiscEstimate

namespace Hilbert16.Flags.Gaussian.Request
open Complexify DiscEstimate
variable {ι β : Type} [Fintype ι] {d : ℕ} {m : Filter β} {C ε : ℝ} {y : ι → ℝ}
  {Q : β → Request ι d} {g : (ι → ℂ) → ℂ}

theorem Receding.tiny (h : Receding Q y C m) (hg : AnalyticAt ℂ g (lift y)) (h₀ : g (lift y) = 0)
    (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in m,TinyJet (g ∘ (Q x).path y 1 0) N ε (Q x).place := by
  have ht := hg.continuousAt.tendsto.norm.const_mul ((DiscEstimate.cost 1)^N)
  rw [h₀,norm_zero,mul_zero] at ht
  have hh := h.in_strip (hg.eventually_analyticAt.and (ht.eventually_le_const he))
  filter_upwards [hh,h.height.abs.eventually_le_const (by simp : |(0:ℝ)|<1)] with x hh hw
  have hp {w} (hw : |w.im| ≤ 1) : AnalyticAt ℂ (g ∘ (Q x).path y 1 0) w :=
    (hh w hw).1.comp ((Q x).analytic _ _ _ w)
  refine tiny_disc one_pos le_rfl he.le (hp (by simp)) ?_ (hh _ hw).2
  intro w hw
  have hm : |w.im| ≤ 1 := by
    have he := (Complex.abs_im_le_norm (w-((Q x).place.re:ℂ))).trans (show ‖w-((Q x).place.re:ℂ)‖ ≤ 1 by simpa [dist_eq_norm] using hw)
    simpa using he
  refine ⟨(hp hm).restrictScalars.contDiffAt,(hh _ hm).2,?_⟩
  rw [CauchyGreen.dbar_eq_zero (hp hm).differentiableAt,norm_zero,mul_zero]
  positivity

end Hilbert16.Flags.Gaussian.Request

namespace Hilbert16.Flags.Layout.TargetFamily
open DiscEstimate Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} [l.NeBot] {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C : ℝ} {y : ι → ℝ} {Q : β → Gaussian.Request ι d}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {F : Point n (ι → ℂ) → ℂ} {g : (ι → ℂ) → ℂ}

theorem TargetJets.tiny (h : P.TargetJets bg Q)
    (ht : Gaussian.Request.Receding Q y C m)
    (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
    (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B (Fin.last n) 1)
    (hj : L.ProfileJets bg (lift y) F g) (ha : AnalyticAt ℂ g (lift y)) (hz : g (lift y) = 0)
    (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in m,TinyJet (L.onPath bg F (P.anchor x) ((Q x).path y 1 0)) N ε (P.place x) := by
  filter_upwards [h.profile ht hg hs hc hj N (half_pos he),ht.tiny ha hz N (half_pos he),h.place] with x h₁ h₂ h₃
  rw [h₃] at h₂
  simpa only [sub_add_cancel,add_halves] using h₁.add h₂

end Hilbert16.Flags.Layout.TargetFamily

