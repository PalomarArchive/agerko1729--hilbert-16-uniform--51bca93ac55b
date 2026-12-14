module

public import Hilbert16.Flags.BandSeed

@[expose] public section

/-! Actual test backgrounds obtain their rates from
the real implicit solution and its first derivative. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)

def scene (v : β → ℝ) : L.TargetFamily m B (Y := ι → ℂ) :=
  ⟨P.a,P.atHeight v,.inl P.far,by simpa only [atHeight,point_re] using P.lower,fun x i => bg i ∘ φ x,P.observed φ v⟩

def buffered (v : β → ℝ) :=
  ∃ ε > 0,∀ᶠ x in m,P.atHeight v x ∈
    L.targetCore (P.a x) (fun i => bg i ∘ P.provision bg w F φ 3 x) B (Fin.last n) (1+ε)

variable {P bg w F φ} {c : ℝ} {g : β → ℂ → ℂ}

variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg (lift w) F c W₀)
  (ha : P.Data φ) (h : (P.solved hg hs hp).Corrects bg w F (translate φ w (P.move bg w F)) g)
include hg hs hp ha h

namespace Corrects

variable (v : β → ℝ)
local notation "H" => P.equation bg w F φ
local notation "R" => proxy hg hs hp ha h
local notation "T" => P.observed (translate φ w (P.move bg w F)) v

variable {ψ : β → ℂ → ι → ℂ}

lemma branch_path (x : β) (z : ℂ) :
    (R).path x z = φ x z + P.branchFn bg w F g x z • lift w := by
  simp only [branchFn,add_smul,← add_assoc];rfl

lemma seam_identity (d : ℕ) :
    ∀ᶠ x in m,P.provision bg w F φ d x ∘ ofReal =ᶠ[𝓝 (P.u x)] (R).path x ∘ ofReal ∧
      P.landing bg w F φ x ∘ ofReal =ᶠ[𝓝 (P.u x)] (R).path x ∘ ofReal := by
  filter_upwards [agrees hg hs hp ha h] with x hh
  constructor
  · filter_upwards [hh.agrees] with u hu
    rw [comp_apply,comp_apply,branch_path,provision,prolong,seed_axis,hu];rfl
  filter_upwards [hh.agrees_on.trans hh.agrees] with u hu
  rw [comp_apply,comp_apply,branch_path,landing,prolong]
  exact congrArg (fun a => φ x u + a • lift w) hu

lemma scene_reach (he : ∀ᶠ x in m,ψ x ∘ ofReal =ᶠ[𝓝 (P.u x)] (R).path x ∘ ofReal) :
    ∀ᶠ x in m,(P.scene bg ψ v).Reaches bg x (lift ((P.solved hg hs hp).val x)) (lift ((R).jets 1 x)) := by
  let Q := P.solved hg hs hp
  have hx : ∀ᶠ x in m,∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift (Q.val x)) := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : L.dep i
    · exact (((analytic_lift y).continuousAt.tendsto.comp Q.near).eventually (hg i hi).eventually_analyticAt).mono fun _ h _ => h
    exact .of_forall fun _ hj => (hi hj).elim
  filter_upwards [hx,he,(R).regular,(R).value,(R).deriv 1 one_pos] with x hx he hd hv hi
  change (R).path x (P.u x:ℂ) = lift (Q.val x) at hv
  have hu : (P.scene bg ψ v).place x = Flags.point (P.u x) (v x) := rfl
  rw [iteratedDeriv_one] at hi
  have hw : HasDerivAt ((R).path x) (lift ((R).jets 1 x)) (P.u x:ℂ) := hi ▸ hd.differentiableAt.hasDerivAt
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · intro i _
    rw [hu,point_re]
    exact congrArg _ (he.self_of_nhds.trans hv).symm
  intro i hi
  rw [hu,point_re]
  have ht := (hx i hi).differentiableAt.hasFDerivAt
  rw [← hv] at ht
  have hj := (ht.comp_hasDerivAt _ hw).comp_ofReal
  rw [hv] at hj
  exact hj.congr_of_eventuallyEq (he.fun_comp (bg i))

lemma provision_jets (d : ℕ) (hd : 0 < d) :
    (P.scene bg (P.provision bg w F φ d) v).TargetJets bg ((R).request v ((R).pose v T d) d) :=
  ⟨hd,.of_forall fun _ => rfl,(reaches hg hs hp ha h v d).mono (fun _ h => h.1.symm),
    scene_reach hg hs hp ha h v ((seam_identity hg hs hp ha h d).mono fun _ h => h.1)⟩

lemma landing_jets (d : ℕ) (hd : 0 < d) :
    (P.scene bg (P.landing bg w F φ) v).TargetJets bg ((R).request v ((R).chosen v T) d) :=
  ⟨hd,.of_forall fun _ => rfl,(reaches hg hs hp ha h v d).mono (fun _ h => h.2.symm),
    scene_reach hg hs hp ha h v ((seam_identity hg hs hp ha h d).mono fun _ h => h.2)⟩

end Corrects
end Hilbert16.Flags.Layout.ArcCenters
