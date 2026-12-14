module

public import Hilbert16.Flags.Variations.AxisPaths
public import Hilbert16.Flags.Variations.RayRow
public import Hilbert16.Flags.DirectionalTracks
public import Hilbert16.Flags.DeckSmooth

@[expose] public section

/-! There are no angular cutoffs above the highest level. Thus
the antiholomorphic defect vanishes on open neighbourhoods of
real inputs, giving actual analyticity of the restored row. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "b" => background bg D.seed

open Response CauchyGreen
local notation "ω" => D.active bg (B+1) (Fin.last n) A p δ

omit [Fintype ι] in
theorem differentiable_top {G : ℂ → ℂ} {s : ℂ} {z : Point n (ι→ℂ)} {r : ℝ} {N : ℕ}
    (hd : DifferentiableAt ℝ G s) (he : L.JetDamped (Fin.last n) z r (defectSize N G s)) :
    DifferentiableAt ℂ G s := by
  have hz := defectSize_le (F := G) (t := s) (Nat.zero_le N)
  rw [top_damping he,norm_iteratedFDeriv_zero,norm_le_zero_iff] at hz
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨hd,?_⟩
  rw [TrialSegment.direction_eq G s I,hz,mul_zero,add_zero,smul_eq_mul]

theorem Draft.analytic_top [l.NeBot] (h : D.Draft bg B y d) (hc : L.FreezeContext M y bg)
    (hA : M ≤ A) (hp : 2 ≤ p) {G : β → ℂ → ι → ℂ} {z : β × ℂ → Point n (ι→ℂ)}
    {H : Site L (Fin.last n) z Prod.snd ω} (hg : H.masks.Live Prod.snd (G ∘ Prod.fst)) :
    ∀ᶠ x in Ω,AnalyticAt ℂ (G x.1) x.2.re := by
  have hh : ∀ᶠ x in ω,∀ j,DifferentiableAt ℂ (fun t => G x.1 t j) x.2 := by
    apply eventually_all.mpr;intro j
    obtain ⟨r,_,hr⟩ := H.defects hg j 0
    filter_upwards [hr,((hg.component j).exp 1).regular] with x he hd
    exact differentiable_top (hd.differentiableAt one_ne_zero) he
  filter_upwards [h.near_top hc hA hp hh] with x hx
  exact AnalyticAt.pi fun j => analyticAt_iff_eventually_differentiableAt.mpr (hx.mono fun _ ht => ht j)

theorem Draft.agrees_top [l.NeBot] (h : D.Draft bg B y d) (hc : L.FreezeContext M y bg)
    (hA : M ≤ A) (hp : 2 ≤ p) {N : ℕ} (hN : N ≠ 0) {C : ℝ}
    (hg : ∀ᶠ x in ω,‖D.row (Fin.last n) x.1 x.2-D.seed x.1 x.2‖ ≤ C*|x.2.im|^N) :
    ∀ᶠ x in Ω,D.row (Fin.last n) x.1 ∘ ofReal =ᶠ[𝓝 x.2.re] D.seed x.1 ∘ ofReal := by
  filter_upwards [h.near_top hc hA hp hg] with x hx
  filter_upwards [continuous_ofReal.continuousAt.tendsto.eventually hx] with t ht
  simp only [ofReal_im,abs_zero,zero_pow hN,mul_zero,norm_le_zero_iff,sub_eq_zero] at ht
  exact ht

end Hilbert16.Flags.Layout.Deck


