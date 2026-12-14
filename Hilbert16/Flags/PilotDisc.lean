module

public import Hilbert16.Flags.SeamArrival
public import Hilbert16.Flags.Intrinsic.Columns
public import Hilbert16.Flags.RadialUniqueness

@[expose] public section

/-! Uniform convergence on unit discs implies recession
of every prescribed finite jet on the real axis. -/

noncomputable section
open Function Set Filter Topology Complex Metric
namespace Hilbert16.Flags.RealProfile
open Layout Deck Complexify
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {s : Filter γ}
    {n : ℕ} {f : Frame α} {L : Layout f l n} {B : ℝ} {P : Profile n ι}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {y : ι→ℝ} {φ : β→ℂ→ι→ℂ} {U : β→ℝ→ℝ}
local notation "Y" => (ι→ℂ)

theorem Pilot.plus (y : ι→ℝ) (ha : ∀ x z,AnalyticAt ℂ (φ x) z)
    (hr : ∀ x (u : ℝ),lift (retract (φ x u)) = φ x u)
    (hb : ∀ᶠ x in m,∀ u : ℝ,∀ z ∈ closedBall (u:ℂ) 1,‖φ x z‖ ≤ U x u)
    (ht : Tendsto (fun x => U x.1 x.2.re) (late m B) (𝓝 0))
    (hf : ∀ᶠ x in m,Tendsto (U x) atTop (𝓝 0)) :
    Pilot m B y (fun x z => lift y+φ x z) := by
  let ψ x z := lift y+φ x z
  have hh (x : β) (z : ℂ) : AnalyticAt ℂ (ψ x) z := analyticAt_const.add (ha x z)
  have he (x : β) (u : ℝ) : lift (retract (ψ x u))=ψ x u := by
    unfold ψ
    rw [← hr x u]
    ext j;exact ofReal_add _ _
  have hjet (x : β) (u : ℝ) (k : ℕ) (hk : 0 < k)
      (hc : ∀ z ∈ closedBall (u:ℂ) 1,‖φ x z‖ ≤ U x u) :
      ‖iteratedDeriv k (ψ x) (u:ℂ)‖ ≤ k.factorial * U x u := by
    rw [show ψ x = fun z => lift y+φ x z from rfl,iteratedDeriv_const_add hk]
    have hd : DiffContOnCl ℂ (φ x) (ball (u:ℂ) 1) :=
      ⟨fun _ _ => (ha x _).differentiableAt.differentiableWithinAt,fun _ _ => (ha x _).continuousAt.continuousWithinAt⟩
    simpa only [one_pow,div_one] using norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k one_pos hd
      (fun _ h => hc _ (sphere_subset_closedBall h))
  have hc := (late.far (B:=B)).eventually hb
  have hp : Tendsto (fun x => φ x.1 (x.2.re:ℂ)) (late m B) (𝓝 0) :=
    squeeze_zero_norm' (hc.mono fun _ h => h _ _ (mem_closedBall_self zero_le_one)) ht
  change Pilot m B y ψ
  refine ⟨⟨.of_forall (fun x => ⟨hh _ _,.of_forall (he x.1)⟩),?_,?_⟩,?_,?_⟩
  · simpa only [add_zero] using hp.const_add (lift y)
  · intro k hk
    refine squeeze_zero_norm' (hc.mono fun x h => hjet _ _ k hk (h _)) ?_
    simpa only [mul_zero] using ht.const_mul (k.factorial:ℝ)
  · intro N
    filter_upwards [hf,hb] with x hf hb
    refine ⟨.of_forall (fun u => ⟨hh x u,.of_forall (he x)⟩),?_,?_⟩
    · have hp' : Tendsto (fun u : ℝ => φ x u) atTop (𝓝 0) :=
        squeeze_zero_norm' (.of_forall (fun u => hb u _ (mem_closedBall_self zero_le_one))) hf
      simpa only [add_zero] using hp'.const_add (lift y)
    intro k hk _
    refine squeeze_zero_norm' (.of_forall (fun u => hjet x u k hk (hb u))) ?_
    simpa only [mul_zero] using hf.const_mul (k.factorial:ℝ)
  refine ⟨1,⟨one_pos,le_rfl⟩,‖lift y‖+1,by positivity,?_⟩
  filter_upwards [ht.eventually_le_const one_pos,hc] with x ht hc z hz
  exact ⟨hh _ _,(norm_add_le _ _).trans (add_le_add_right ((hc _ z hz).trans ht) _)⟩

lemma Pilot.window (C : P.Columns E) {b : E} (hy : C.prj (lift y) = incline E b)
    (w : β→E) {t : β→ℂ→ℂ} (ha : ∀ x z,AnalyticAt ℂ (t x) z)
    (hr : ∀ x (u : ℝ),(t x u).im=0)
    (hb : ∀ᶠ x in m,∀ u : ℝ,∀ z ∈ closedBall (u:ℂ) 1,‖t x z‖ * ‖C.inc (incline E (w x))‖ ≤ U x u)
    (ht : Tendsto (fun x => U x.1 x.2.re) (late m B) (𝓝 0))
    (hf : ∀ᶠ x in m,Tendsto (U x) atTop (𝓝 0)) :
    Pilot m B y (fun x z => C.window y (radial b (w x) (t x z))) := by
  simp only [Profile.Columns.window,radial,hy,add_sub_cancel_left,map_smul]
  refine Pilot.plus y (fun x z => (ha x z).smul analyticAt_const) ?_ ?_ ht hf
  · intro x u
    rw [← C.real (w x)]
    have he : t x u = ((t x u).re:ℂ) := Complex.ext rfl (hr x u)
    rw [he]
    ext j;simp [Complexify.lift,retract,mul_re]
  filter_upwards [hb] with x h u z hz
  rw [norm_smul]
  exact h u z hz

end Hilbert16.Flags.RealProfile

