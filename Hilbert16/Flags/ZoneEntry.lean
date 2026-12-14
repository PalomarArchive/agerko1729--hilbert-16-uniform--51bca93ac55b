module

public import Hilbert16.Flags.ZoneSeed
public import Hilbert16.Flags.ZoneOpen

@[expose] public section

/-! The actual branch reaches the enlarged side with
all receding jet data of its real implicit germ. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ) (v : β → ℝ) (A p : ℝ) (s : ℕ)

def Zoned :=
  ∀ᶠ x in m,P.atHeight v x ∈ L.targetZone (P.a x) (fun i => bg i ∘ P.provision bg w F φ s x) A B p (Fin.last n)

structure Admitted : Prop where
  safe : ∀ᶠ x in m,SafeAt (P.equation bg w F φ x) s (P.atHeight v x)
  tight : ∀ᶠ x in m,P.atHeight v x ∈ L.strictZone (P.a x) (fun i => bg i ∘ P.landingAt bg w F φ s x) A B (p+1) (Fin.last n)
  visits : Tendsto (P.scene bg (P.landingAt bg w F φ s) v).point m (L.wideFilter y bg A)
  jets : ∀ d,0 < d → ∃ Q : β → Gaussian.Request ι d,∃ C,
    (P.scene bg (P.landingAt bg w F φ s) v).BufferedZone A y bg Q C (p+1)

variable {P bg w F φ v A p s} {c : ℝ} {g : β → ℂ → ℂ}
variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hp : L.WidePivot y bg (lift w) F c A) (ha : P.Data φ)
  (h : (P.solved hg hs hp.profile).Corrects bg w F (translate φ w (P.move bg w F)) g)
  (hb : P.Around φ) (hv : Tendsto v m (𝓝 0)) (h₂ : 2 ≤ p) (hd : p+4 ≤ (s:ℝ))
  (hc : P.Zoned bg w F φ v A p s)

namespace Corrects
local notation "H" => P.equation bg w F φ
local notation "R" => proxy hg hs hp.profile ha h
local notation "T" => P.observed (translate φ w (P.move bg w F)) v
local notation "X" => P.scene bg (P.provision bg w F φ s) v
local notation "Z" => P.scene bg (P.landingAt bg w F φ s) v
include hg hs hp ha h hb hv h₂ hd hc

theorem in_zone : (R).InZone v T A (p+1) s := by
  obtain ⟨C,ht⟩ := entry hg hs hp.profile ha h hb hv s
  have hd' : 0 < s := by exact_mod_cast (show (0:ℝ) < s by linarith)
  let Y := (R).predictor v T s
  have hr := (R).recedes hg hs hp.profile hv ((R).predicts ht)
  have hX := provision_jets hg hs hp.profile ha h v s hd'
  have hY : Y.TargetJets bg _ := request_jets P.far _ hg hr hd'
  have hu : (Y.ord-(X).ord) =O[m] (fun x => |((X).place x).im|^(s+3)) := by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [hX.target,hY.target] with x hx hy
    change ‖Y.ord x-(X).ord x‖ ≤ _
    rw [← hx,← hy,sub_self,norm_zero,zero_mul]
  exact (hX.compare_zone (U := Y) hr hg hs rfl rfl hY.reach s hu hp.pos h₂ (lt_add_one p) (by linarith) hc).mono fun _ h => h.1

theorem admitted : P.Admitted bg w F φ v A p s := by
  have hd' : 0 < s := by exact_mod_cast (show (0:ℝ) < s by linarith)
  have he := entry hg hs hp.profile ha h hb hv
  have h₃ := in_zone hg hs hp ha h hb hv h₂ hd hc
  have h₄ : 2 ≤ p+1 := by linarith
  have h₅ : p+1+3 ≤ (s:ℝ) := by linarith
  have hq := (R).capture_zone hg hs hp hv he h₄ h₅ h₃ le_rfl
  have hX := provision_jets hg hs hp.profile ha h v s hd'
  have hr := (R).recedes hg hs hp.profile hv ((R).predicts (he s).choose_spec)
  have hZ := landAt_jets hg hs hp.profile ha h v s s hd'
  have hf : ((Z).ord-(X).ord) =O[m] (fun x => |((X).place x).im|^(s+3)) := by
    refine IsBigO.of_bound ‖lift w‖ ?_
    filter_upwards [hX.target,hZ.target,((R).zone_error hg hs hp hv he h₄ h₅ h₃ s).bound one_pos] with x hx hz hu
    change ‖(Z).ord x-(X).ord x‖ ≤ ‖lift w‖*‖|(Flags.point (P.u x) (v x)).im|^(s+3)‖
    rw [← hx,← hz,point_im]
    change ‖(R).chosenAt v T s x-(R).pose v T s x‖ ≤ _
    rw [RootArc.chosenAt,RootArc.pose,add_sub_add_left_eq_sub,← sub_smul,norm_smul,mul_comm]
    rw [one_mul] at hu
    exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
  have ht := hX.compare_zone (U := Z) hr hg hs rfl rfl hZ.reach s hf hp.pos h₂ (lt_add_one p) (by linarith) hc
  refine ⟨safe_at hg hs hp.profile ha h v s hq,ht,hq.interior.congr' ?_,fun d hd => ?_⟩
  · filter_upwards [hZ.target,hZ.reach] with x hx hr
    rw [hr.point,← hx];rfl
  obtain ⟨C,hC⟩ := (R).zone_close hg hs hp hv he h₄ h₅ h₃ d
  exact ⟨_,C,landAt_jets hg hs hp.profile ha h v s d hd,hC,h₄,ht.mono fun _ h => h.1,P.far⟩

end Corrects

include hg hs hp ha hb hv h₂ hd hc
theorem Data.admitted (hi : L.incoming y bg F) : P.Admitted bg w F φ v A p s := by
  obtain ⟨g,h⟩ := ha.branch hg hs hp.profile hi
  exact Corrects.admitted hg hs hp ha h hb hv h₂ hd hc

end Hilbert16.Flags.Layout.ArcCenters
