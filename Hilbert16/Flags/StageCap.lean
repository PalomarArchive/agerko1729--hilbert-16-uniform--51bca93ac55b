module

public import Hilbert16.Flags.ThickCap

@[expose] public section

/-! Smooth interpolation at a common accuracy on all protected
stages. The real axis itself uses the exact analytic branch. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
    {a : α} {b : Fin (n+1) → ℂ → ℂ} {ε A B p : ℝ} {z : ℂ}

lemma Tapers.axis (h : L.Tapers a b ε A B p z) (hz : z.im = 0) (s : Fin (n+1) → ℂ → ℂ) (g : ℂ → ℂ) :
    z ∈ L.targetActive a b A B p (Fin.last n) (5*ε) ∧
      ∀ u,fullBlend (L.gates a b ε) s g u =ᶠ[𝓝 z] s (Fin.last n) := by
  have hh : Highest (L.gates a b ε) z (Fin.last n) := by
    refine ⟨fun he => ?_,fun _ ht => (ht.not_ge (Fin.le_last _)).elim⟩
    have hu := he.eq_of_nhds
    simp [Layout.gates,taper,hz] at hu
  have ho : L.gates a b ε (Fin.last n) =ᶠ[𝓝 z] 1 := by
    by_contra he
    have hu := (h.highest_belt hh he).2.2.2.1
    rw [hz,abs_zero,zero_mul] at hu
    linarith
  exact ⟨(h.highest hh).2,fun u => stageBlend_one _ _ _ u _ ho⟩

lemma Tapers.cap (h : L.Tapers a b ε A B p z) {s : Fin (n+1) → ℂ → ℂ} {g : ℂ → ℂ}
    {r : ℝ} {u N j q : ℕ} (hr : r ∈ Ioc 0 1) (hu : L.Protected a b A B p u z)
    (hs : ∀ i,z ∈ L.targetActive a b A B p i (5*ε) → JetCap N (s i-g) z (r^(q+j)))
    (hd : ∀ i,Highest (L.gates a b ε) z i → ¬L.gates a b ε i =ᶠ[𝓝 z] 1 →
      JetCap N (L.gates a b ε i) z (r^j)⁻¹) :
    JetCap N (fullBlend (L.gates a b ε) s g u-g) z ((1+2^(N+1))*r^q) := by
  have h₀ : 0 < r := hr.1
  have he : r^(q+j) ≤ r^q := pow_le_pow_of_le_one hr.1.le hr.2 (by omega)
  obtain ⟨_,_,hw⟩|⟨i,hi,_,hw⟩|⟨i,_,hi,ht,hw⟩ := h.cases s g hu
  · refine (JetCap.vanish (by positivity)).congr ?_
    filter_upwards [hw] with w hw
    simp [hw]
  · exact ((hs i hi).congr (hw.symm.sub .rfl)).weaken (he.trans (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_right (by positivity))))
  have hb := h.highest_belt hi ht
  have hc : JetCap N (lowerField s g i-g) z (r^(q+j)) := by
    unfold lowerField
    split
    · rw [sub_self];exact JetCap.vanish (by positivity)
    exact hs _ (hb.2.1 ‹i ≠ 0›)
  refine (((hd i hi ht).mix (hs i hb.1) hc).congr (hw.symm.sub .rfl)).weaken ?_
  have hcost : (r^j)⁻¹*r^(q+j) = r^q := by rw [Nat.add_comm,pow_add,inv_mul_cancel_left₀ (by positivity)]
  rw [pow_succ]
  calc
    _ = r^(q+j) + 2^N*2*((r^j)⁻¹*r^(q+j)) := by ring
    _ ≤ _ := by rw [hcost,add_mul,one_mul];exact add_le_add_left he _

end Hilbert16.Flags.Layout

open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)

variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)

variable (v : β → ℝ) (A p : ℝ) (k : ℕ)

variable {P bg w F φ U i d k A p v} {V : Tree n (ι → ℂ) (n+1)}
  {c M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))

  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+4 ≤ (d:ℝ))
local notation "T" => P.provision bg w U.root φ (d+2)
local notation "X" => P.scene bg T v
local notation "z" => P.atHeight v
local notation "σ" => P.layerShift bg w φ U
local notation "a" => P.adjustment bg w φ U
local notation "r" => TargetFamily.discSize X (d+3)
local notation "K" => P.equation bg w U.root φ

variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
    (hk : p ≤ (k:ℝ))
local notation "e" => TargetFamily.part X A p i
local notation "H" => (fun x => seed (K x) (d+2))
local notation "W" => (P.switched bg w φ U (d+2))
local notation "χ" => P.switches bg w φ U (d+2)
local notation "b" => TargetFamily.background X

include hg hs hp hi ha hb hv hM hA h₂ hd hf hk
theorem Data.switched_cap : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ N q : ℕ,N+(q+(4*N+1)+1+(k+3)*N) ≤ d+3 →
    ∀ᶠ x in m,∀ u,L.Protected (P.a x) (b x) A B p u (z x) → v x ≠ 0 →
      JetCap N (W ε u x-H x) (z x) ((1+2^(N+1))*|v x|^q) := by
  have ht := taper_width.eventually (eventually_all.mpr fun i => ha.thick_cap hg hs hp hi hb hv hM hA h₂ hd hf hk (i:=i))
  filter_upwards [ht,TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε ht he N q hq
  have hgate := eventually_all.mpr fun i => eventually_inf_principal.mp (ha.gate_cap hg hs hp hi hb hv hM hA h₂ (d:=d) (i:=i) he N)
  have hrow := eventually_all.mpr fun i => eventually_inf_principal.mp (ht i N (q+(4*N+1)) hq)
  filter_upwards [ha.tapers hg hs hp.outer.profile hi hv hb hM hA h₂ (by omega : 0 < d+2) he,
    hrow,hgate,hv.abs.eventually_le_const (by simp : |(0:ℝ)| < 1)] with x hx hrow hgate hs u hu hv
  exact hx.cap (j:=4*N+1) ⟨abs_pos.mpr hv,hs⟩ hu (fun i hi => hrow i hi hv) (fun i hi ht => hgate i ⟨hi,ht⟩)

end Hilbert16.Flags.Layout.ArcCenters

