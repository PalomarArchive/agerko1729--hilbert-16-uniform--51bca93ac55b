module

public import Hilbert16.Flags.SeamCarrier
public import Hilbert16.Flags.Variations.Origin

@[expose] public section

/-! Receding real sections supply the exact pilots and
affine conditions for the restored complex bands. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}

variable {y' : ι→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ}
local notation "F" => field L bg g D
local notation "g₁" => inheritState v F g
local notation "P₁" => Profile.step P (lift v) D
open Layout.Deck Metric

variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}
local notation "ψ" => (fun x => Gaussian.Request.path (Q x) y 1 0)

variable (h : Carrier L B y bg P g y') (ha : Tendsto a m l)
include h ha

lemma Carrier.solved (hp : SeamJets m B y φ)
    (hd : ∃ r ∈ Ioc (0:ℝ) 1,∃ K ≥ 0,∀ᶠ x in late m B,
      ∀ z ∈ closedBall (x.2.re:ℂ) r,AnalyticAt ℂ (φ x.1) z ∧ ‖φ x.1 z‖ ≤ K) :
    SolvedTrace P L bg a m B y' (state g a φ) φ := by
  have he := h.trace ha hp
  have hu : ∀ᶠ x in late m B,∀ᶠ t:ℝ in 𝓝 x.2.re,
      Solved L bg P (a x.1) (arc (φ x.1) t) (state g a φ x.1 t) := by
    filter_upwards [he] with x he
    exact (continuous_ofReal.tendsto _).eventually he
  exact ⟨h.seam ha hp,⟨hd,hp.regular.mono fun _ h => h.2,hu.mono fun _ h => h.mono fun _ h => h.1⟩,
    hu.mono fun _ h => h.mono fun _ h => h.2⟩

omit h ha in
lemma gaussian_disc (hq : Gaussian.Request.Receding Q y C m) :
    ∃ r ∈ Ioc (0:ℝ) 1,∃ K ≥ 0,∀ᶠ x in late m B,
      ∀ z ∈ closedBall (x.2.re:ℂ) r,AnalyticAt ℂ (ψ x.1) z ∧ ‖ψ x.1 z‖ ≤ K := by
  refine ⟨1,⟨one_pos,le_rfl⟩,1+‖lift y‖,by positivity,?_⟩
  filter_upwards [late.far.eventually (hq.uniform 0 one_pos)] with x hx z hz
  have ht : |z.im| ≤ 1 := by
    simpa using (abs_im_le_norm (z-(x.2.re:ℂ))).trans
      (show ‖z-(x.2.re:ℂ)‖ ≤ 1 by simpa only [mem_closedBall,dist_eq_norm] using hz)
  specialize hx z ht
  simp only [ite_true] at hx
  refine ⟨(Q x.1).analytic y 1 0 z,?_⟩
  exact (sub_le_iff_le_add).mp ((norm_sub_norm_le _ _).trans hx.le)

theorem Carrier.gaussian (hq : Gaussian.Request.Receding Q y C m) :
    SolvedTrace P L bg a m B y' (state g a ψ) ψ :=
  h.solved ha (hq.seamJets B) (gaussian_disc hq)

theorem Carrier.gaussian_rays (N : ℕ) :
    ∀ᶠ x in m,RayJets y' (state g a ψ x) N :=
  h.rays ha (.of_forall fun x => (Q x).rayJets y N)

end Hilbert16.Flags.RealProfile



