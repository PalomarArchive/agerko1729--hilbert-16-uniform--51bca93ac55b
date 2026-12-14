module

public import Hilbert16.Flags.ArcLocal

@[expose] public section

/-! Holomorphic continuation of the actual branch on
all buffered receding complex arcs. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)

variable {P bg w F φ} {v : β → ℝ} {c : ℝ} [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hp : L.PivotProfile y bg (lift w) F c) (hi : L.incoming y bg F)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
local notation "S" => P.provision bg w F φ 3
local notation "X" => P.scene bg S v
local notation "H" => P.equation bg w F φ

local notation "W" => P.scene bg (P.landing bg w F φ) v
include hg hs hp hi ha hb hv

theorem Data.holomorphic (hc : P.buffered bg w F φ v) :
    ∀ᶠ x in m,AnalyticAt ℂ (BandRoot.solve (H x)) (P.atHeight v x) ∧
      AnalyticAt ℂ (P.landing bg w F φ x) (P.atHeight v x) ∧
        ∀ᶠ z in 𝓝 (P.atHeight v x),H x (z,BandRoot.solve (H x) z) = 0 := by
  obtain ⟨g,h⟩ := ha.branch hg hs hp hi
  obtain ⟨ε,_,ht⟩ := ha.padded_open hg hs hp hi hb hv hc
  obtain ⟨_,hu,hr⟩ := ha.inside hg hs hp hi hb hv hc
  obtain ⟨Q,C,hh,hQ⟩ := hr 1 one_pos
  have hh := near_background hg (hh.target_limit.congr' hQ.target)
  filter_upwards [ha.safe_local hg hs hp hi hb hv hc,ht,hu.eventually hp.analytic,(hp.speed.comp hu).eventually_ne hp.unit,
    hh,hQ.reach,Corrects.agrees hg hs hp ha h,hb.regular hv] with x hq ht hf hd hg he hG hx
  let z := P.atHeight v x
  let r := BandRoot.solve (H x) z
  let J := fun t : ℂ × ℂ => (t.1,φ x t.1 + t.2 • lift w)
  have hj : AnalyticAt ℂ J (z,r) := analyticAt_fst.prod ((hx.comp_of_eq analyticAt_fst rfl).add (analyticAt_snd.smul analyticAt_const))
  have hpoint : L.jointPoint bg (P.a x) (J (z,r)) = (W).point x := he.point.symm
  have hd' : AnalyticAt ℂ (H x) (z,r) := by
    have hb : AnalyticAt ℂ (L.jointPoint bg (P.a x)) (J (z,r)) :=
      L.jointPoint_analytic bg hg (fun j => ht.1.2.2 j (Fin.le_last j))
    exact hf.comp_of_eq (hb.comp hj) hpoint
  let t := L.jointPoint bg (P.a x) (z,φ x z)
  have ht' (s : ℂ) : L.trialPoint bg (lift w) t s = L.jointPoint bg (P.a x) (J (z,s)) := L.joint_trial bg (lift w) _ _ _ s
  have he : (fun s => H x (z,s)) = L.trialField bg (lift w) F t := funext fun s => congrArg F (ht' s).symm
  have hh : deriv (fun s => H x (z,s)) r ≠ 0 := by
    have hg' := L.trial_deriv bg (lift w) (F := F) (w := t) (t := r)
      (by rw [ht',hpoint];exact hg) (by rw [ht',hpoint];exact hf)
    rw [he,hg'.deriv,ht',hpoint];exact hd
  have hu : z.re = P.u x := point_re _ _
  have hg := (hu.symm ▸ hG).holomorphic hd' hh hq
  exact ⟨hg,hx.add (hg.smul analyticAt_const),hq.mono fun _ h => h.2.1⟩

end Hilbert16.Flags.Layout.ArcCenters

