module

public import Hilbert16.Flags.Zone.ArcChange
public import Hilbert16.Flags.ArcOpen

@[expose] public section

/-! Polynomial discs around active points of the provisional solve
stay active with looser margins. The order depends only on the
shape parameter, independently of the depth of the solve. -/

noncomputable section
open Function Set Filter Topology Metric Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {w : ι → ℝ} {F : Point n (ι → ℂ) → ℂ}
  {φ : β → ℂ → ι → ℂ} {v r : β → ℝ} {d k : ℕ} {i j : Fin (n+1)} {R : ℝ}
  {c : ℝ} [l.NeBot] {W₀ : Filter (Point n (ι → ℂ))}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.PivotProfile y bg (lift w) F c W₀) (hi : L.incoming y bg F)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0)) (hr : Tendsto r m (𝓝 0))

local notation "Q" => P.provision bg w F φ d
local notation "X" => P.scene bg Q v
local notation "Y" => scene (ha.disc hb v hr) bg (Q ∘ Prod.fst) (im ∘ Prod.snd)
local notation "z" => P.atHeight v

include hg hs hp hi ha hb hv
lemma Data.provision_attains (hd : 0 < d) : Nonempty ((X).Attains bg univ) := by
  obtain ⟨⟨H,C,ht,hH⟩,_⟩ := ha.regionsAt hg hs hp hi hb hv d hd
  exact hH.attains ht hg hs univ_mem

include hr
lemma Data.disc_attains (hd : 0 < d) : Nonempty ((Y).Attains bg univ) := by
  obtain ⟨ht,hu⟩ := ha.in_disc hb v hr
  have he : Tendsto (im ∘ z) m (𝓝 0) := by simpa only [comp_def,atHeight,point_im] using hv
  exact ht.provision_attains hg hs hp hi hu (surround.height hr he) hd

variable {A p q ε η : ℝ} (hd : 0 < d) (hR : ∀ᶠ x in m,r x ≤ R*|v x|^(k+3))
include hd hR

theorem Data.surround_active (hA : 0 ≤ A) (hp' : 2 ≤ p) (hq : p < q) (hk : p ≤ (k:ℝ))
    (he : 0 ≤ ε) (he' : ε < η) (i : Fin (n+1)) :
    surround ((X).part A p i ε) z r ≤ (Y).part A q i η := by
  obtain ⟨S⟩ := ha.provision_attains hg hs hp hi hb hv hd
  obtain ⟨T⟩ := ha.disc_attains hg hs hp hi hb hv hr hd
  have hg' := ha.provision_gap (d:=d) hg hs hp hi hb hv hr hR
  have ht : Tendsto (fun x => ((X).place x).im) m (𝓝 0) := by
    simpa only [scene,atHeight,point_im] using hv
  exact hg'.part surround.base S T ht (surround.mono_base TargetFamily.part_le) hA hp' hq hk he he' surround.base

theorem Data.surround_core (he : 0 ≤ ε) (he' : ε < η) (i : Fin (n+1)) :
    ∀ᶠ a in surround m z r,z a.1 ∈ L.targetCore (P.a a.1) ((X).background a.1) B i η →
      a.2 ∈ L.targetCore (P.a a.1) ((X).background a.1) (B+1) i ε := by
  obtain ⟨S⟩ := ha.provision_attains hg hs hp hi hb hv hd
  obtain ⟨T⟩ := ha.disc_attains hg hs hp hi hb hv hr hd
  have hg' := ha.provision_gap (d:=d) hg hs hp hi hb hv hr hR
  have ht : Tendsto (fun x => ((X).place x).im) m (𝓝 0) := by
    simpa only [scene,atHeight,point_im] using hv
  have hu := hg'.carry_back surround.base S T ht he he' i
  rw [show (Y).place = Prod.snd from ha.disc_place hb v hr] at hu
  exact hu

omit hr hR in
theorem Data.thick_provision (hA : 0 ≤ A) (hp' : 2 ≤ p) (hk : p ≤ (k:ℝ))
    (he : 0 ≤ ε) (he' : ε < η) (i : Fin (n+1)) :
    ∀ᶠ x in (X).part A p i ε,∀ t,dist t (z x) ≤ |v x|^(k+3) →
      t ∈ L.targetActive (P.a x) (fun j => bg j ∘ Q x) A (B+1) (p+1) i η := by
  have hr : Tendsto (fun x => |v x|^(k+3)) m (𝓝 0) := by
    simpa only [abs_zero,zero_pow (by omega : k+3 ≠ 0)] using hv.abs.pow (k+3)
  have hx := ha.surround_active (R:=1) hg hs hp hi hb hv hr hd (.of_forall fun _ => (one_mul _).ge)
    hA hp' (lt_add_one _) hk he he' i
  have ht := TargetFamily.part_here.filter_mono hx
  rw [show (scene (ha.disc hb v hr) bg (Q ∘ Prod.fst) (im ∘ Prod.snd)).place = Prod.snd
    from ha.disc_place hb v hr] at ht
  exact surround.every.mp ht

end Hilbert16.Flags.Layout.ArcCenters
