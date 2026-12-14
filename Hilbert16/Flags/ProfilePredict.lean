module

public import Hilbert16.Flags.DeckDraft
public import Hilbert16.Flags.ProfileSplit

@[expose] public section

/-! The forecast correction is entirely in the linear
space of latent displacements. The independent inputs
can therefore be kept holomorphic. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
namespace Deck
variable {φ ψ ξ : ℂ → ι → ℂ} {z : ℂ} {a : ℝ} {d k : ℕ}


variable {P : Profile n ι}

theorem jet_offset (h : AnalyticAt ℂ φ a)
    (he : ∀ᶠ x : ℝ in 𝓝 a,φ x ∈ P.offsets) (k : ℕ) : iteratedDeriv k φ (a:ℂ) ∈ P.offsets := by
  induction k generalizing φ with
  | zero => simpa using he.self_of_nhds
  | succ k ih =>
    rw [iteratedDeriv_succ']
    apply ih h.deriv
    filter_upwards [Complex.continuous_ofReal.continuousAt.eventually h.eventually_analyticAt,
      eventually_eventually_nhds.mpr he] with x hx he
    have hd : HasDerivAt (φ ∘ Complex.ofReal) (deriv φ (x:ℂ)) x :=
      (hx.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x Complex.ofRealCLM.hasDerivAt
    exact Profile.deriv_offset hd he

theorem predict_jets (h : AnalyticAt ℂ φ z.re) (d : ℕ) : predict d φ z = φ z.re +
    ∑ j : Fin (d+2),((TrialSegment.divided (j.val+1) z.im:ℂ)*Complex.I^(j.val+1)) • iteratedDeriv (j.val+1) φ (z.re:ℂ) := by
  funext i
  simp only [predict_eq,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Complex.real_smul,traceAxis.jet i h,mul_assoc]

theorem predict_sub (h : AnalyticAt ℂ φ z.re) (g : AnalyticAt ℂ ψ z.re) (d : ℕ) :
    predict d (φ-ψ) z = predict d φ z-predict d ψ z := by
  rw [predict_jets (h.sub g),predict_jets h,predict_jets g]
  have he (k) : iteratedDeriv k (φ-ψ) (z.re:ℂ) = iteratedDeriv k φ (z.re:ℂ)-iteratedDeriv k ψ (z.re:ℂ) :=
    iteratedDeriv_sub h.contDiffAt g.contDiffAt
  simp only [Pi.sub_apply,he,smul_sub,Finset.sum_sub_distrib]
  abel

theorem predict_offset (h : AnalyticAt ℂ φ z.re) (he : ∀ᶠ x : ℝ in 𝓝 z.re,φ x ∈ P.offsets) (d : ℕ) :
    predict d φ z ∈ P.offsets := by
  obtain ⟨S,hS⟩ := P.offset_subspace
  have hg (k) : iteratedDeriv k φ (z.re:ℂ) ∈ S := by
    have ht := jet_offset h he k
    rwa [← hS] at ht
  rw [predict_jets h,← hS]
  refine S.add_mem (by simpa only [iteratedDeriv_zero] using hg 0) (S.sum_mem fun j _ => ?_)
  exact S.smul_mem _ (hg _)

end Deck

end Hilbert16.Flags.Layout
