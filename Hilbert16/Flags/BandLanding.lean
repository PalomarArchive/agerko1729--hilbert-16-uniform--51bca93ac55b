module

public import Hilbert16.Flags.BandScene

@[expose] public section

/-! Transfer of the correction estimates to the actual
background built with the implicit branch. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)

def Inside (v : β → ℝ) :=
  (∀ᶠ x in m,Safe (P.equation bg w F φ x) (P.atHeight v x)) ∧
    Tendsto (P.scene bg (P.landing bg w F φ) v).point m (L.interiorFilter bg (lift y)) ∧
    ∀ d,0 < d → ∃ Q : β → Gaussian.Request ι d,∃ C,Gaussian.Request.Receding Q y C m ∧
      (P.scene bg (P.landing bg w F φ) v).TargetJets bg Q

variable {P bg w F φ} {c : ℝ} {g : β → ℂ → ℂ}

section
variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg (lift w) F c W₀)
  (ha : P.Data φ) (h : (P.solved hg hs hp).Corrects bg w F (translate φ w (P.move bg w F)) g)
include hg hs hp ha h

namespace Corrects

variable {v : β → ℝ}
local notation "H" => P.equation bg w F φ
local notation "R" => proxy hg hs hp ha h
local notation "T" => P.observed (translate φ w (P.move bg w F)) v

variable (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
include hb hv

lemma entry : (R).accurate v T := accurate h _ (hb.moved w (P.real_solve hg hs hp).1) hv

end Corrects
end

variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hp : L.PivotProfile y bg (lift w) F c)
  (ha : P.Data φ) (h : (P.solved hg hs hp).Corrects bg w F (translate φ w (P.move bg w F)) g)
include hg hs hp ha h

namespace Corrects

variable {v : β → ℝ}
local notation "H" => P.equation bg w F φ
local notation "R" => proxy hg hs hp ha h
local notation "T" => P.observed (translate φ w (P.move bg w F)) v

variable (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
include hb hv

theorem predicted (hc : P.buffered bg w F φ v) : (R).Padded v T 3 := by
  obtain ⟨C,ht⟩ := entry hg hs hp ha h hb hv 3
  let X := P.scene bg (P.provision bg w F φ 3) v
  let Y := (R).predictor v T 3
  have hr := (R).recedes hg hs hp hv ((R).predicts ht)
  have hX := provision_jets hg hs hp ha h v 3 (by omega)
  have hY : Y.TargetJets bg _ := request_jets P.far _ hg hr (by omega)
  have hu : (Y.ord-X.ord) =O[m] (fun x => |(X.place x).im|^3) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [hX.target,hY.target] with x hx hy
    change ‖Y.ord x-X.ord x‖ ≤ _
    rw [← hx,← hy,sub_self,norm_zero,zero_mul]
  obtain ⟨ε,he,hc⟩ := hc
  refine ⟨ε/2,half_pos he,hX.compare (U := Y) hr hg hs rfl rfl hY.reach 0 hu (by positivity) (half_pos he) ?_⟩
  rw [show 1+ε/2+ε/2=1+ε by ring]
  exact hc

theorem inside (hc : P.buffered bg w F φ v) : P.Inside bg w F φ v := by
  have he := entry hg hs hp ha h hb hv
  have ht := predicted hg hs hp ha h hb hv hc
  have hq := (R).capture_all hg hs hp hv he ht le_rfl
  refine ⟨safe hg hs hp ha h v hq,hq.interior.congr' ?_,fun d hd => ?_⟩
  · let X := P.scene bg (P.landing bg w F φ) v
    have hj := landing_jets hg hs hp ha h v 1 one_pos
    filter_upwards [hj.target,hj.reach] with x hx hr
    rw [hr.point,← hx];rfl
  obtain ⟨C,hC⟩ := (R).chosen_close hg hs hp hv he ht d
  exact ⟨_,C,hC,landing_jets hg hs hp ha h v d hd⟩

end Corrects

omit h in
theorem Data.inside {v : β → ℝ} (hi : L.incoming y bg F) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
    (hc : P.buffered bg w F φ v) : P.Inside bg w F φ v := by
  obtain ⟨g,h⟩ := ha.branch hg hs hp hi
  exact Corrects.inside hg hs hp ha h hb hv hc

end Hilbert16.Flags.Layout.ArcCenters
