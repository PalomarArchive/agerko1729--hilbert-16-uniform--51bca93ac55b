module

public import Hilbert16.Flags.JunctionGrade
public import Hilbert16.Flags.BlendJet

@[expose] public section

/-! One additional power of the height absorbs the
fixed constants from real differentiation. -/

noncomputable section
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
theorem Data.thick_cap : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N q : ℕ,N+(q+1+(k+3)*N) ≤ d+3 →
    ∀ᶠ x in e δ,v x ≠ 0 → JetCap N (σ i (d+2) x-H x) (z x) (|v x|^q) := by
  have hd' : p+3 ≤ (d:ℝ) := by linarith
  filter_upwards [ha.thick_jets hg hs hp hi hb hv hM hA h₂ hd hf hk (i:=i),
    ha.layer_data hg hs hp hi hb hv hM hA h₂ hd' hf (i:=i)] with δ ht hs N q hq
  have hj : ∀ᶠ x in e δ,∀ j ∈ Finset.Iic N,v x ≠ 0 →
      ‖iteratedFDeriv ℝ j (a i (d+2) x) (z x)‖ ≤ |v x|^q := by
    refine (eventually_all_finset _).mpr fun j hj => ?_
    have hj := Finset.mem_Iic.mp hj
    obtain ⟨C,hC,hh⟩ := ht j (q+1) ((Nat.add_le_add hj (Nat.add_le_add_left (Nat.mul_le_mul_left _ hj) _)).trans hq)
    filter_upwards [hh,((hv.abs.const_mul C).eventually_le_const (by simp : C*|(0:ℝ)| < 1)).filter_mono TargetFamily.part_le]
      with x hh hu he
    refine (hh he).trans ?_
    rw [pow_succ',← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (one_mul _)
  filter_upwards [hs N 0 (by omega),hj] with x hs hj hv
  rw [show σ i (d+2) x-H x = a i (d+2) x by funext u;simp [layerShift]]
  exact ⟨hs.smooth.of_le (by exact_mod_cast Nat.le_succ N),fun _ h => hj _ (Finset.mem_Iic.mpr h) hv⟩

omit hd hf hk in
lemma Data.gate_cap {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) (N : ℕ) :
    ∀ᶠ x in (X).belt i ε,JetCap N (χ ε x i) (z x) ((|v x|^(4*N+1))⁻¹) := by
  have hh := ha.tapers hg hs hp.outer.profile hi hv hb hM hA h₂ (by omega : 0 < d+2) he
  obtain ⟨⟨Q,C,hr,hQ⟩,_⟩ := ha.regionsAt hg hs hp.outer.profile hi hb hv (d+2) (by omega)
  obtain ⟨S⟩ := hQ.attains hr hg hs univ_mem
  have ht := S.junction_grade (i:=i) (y:=lift y) hh he.1
    (fun j hj => ha.provision_bg hg hs hp.outer.profile hi hv hb N (d+2) hj)
  obtain ⟨D,hD,hd⟩ := ht.cap (.of_forall fun x => by
    have h := L.taper_range (P.a x) (b x) i ε (z x)
    exact (Real.norm_of_nonneg h.1).trans_le h.2)
  filter_upwards [hd,TargetFamily.belt_prop (i:=i) hh,
    ((hv.abs.const_mul D).eventually_le_const (by simp : D*|(0:ℝ)| < 1)).filter_mono TargetFamily.belt_le] with x hx hh hu
  have hv : 0 < |v x| := by
    apply abs_pos.mpr
    intro he
    have ht := hh.2.2.2.1
    rw [show ((X).place x).im = v x from point_im _ _,he,abs_zero,zero_mul] at ht
    linarith
  refine hx.weaken ?_
  change D*((|(z x).im|⁻¹)^4)^N ≤ _
  rw [atHeight,point_im,← pow_mul,inv_pow,pow_succ,mul_inv_rev]
  exact mul_le_mul_of_nonneg_right (by rw [← one_div,le_div_iff₀ hv];exact hu) (by positivity)

end Hilbert16.Flags.Layout.ArcCenters

