module

public import Hilbert16.Transfer.Rapid.Profile

@[expose] public section

/-! Joint analyticity of the packet series and its Gevrey coefficients. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Rapid
variable {L : Letters I} {ω : ℝ} {j i m n : ℕ}
open Residue
variable {δ B : ℝ} {N : ℕ} {u : Charge}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J : Set Y} {F : Family L J} {y : Y} {C d A T : ℝ} {w : List I}
namespace Scheme
variable (P : Scheme F ω)
include P

abbrev Base (Y : Type) := (ℂ × ℂ) × Y

def BaseDomain (_P : Scheme F ω) (δ : ℝ) (i : ℕ) :=
  {x : Base Y | ‖x.1.2‖ < 1 ∧ 3*rate ω δ i*‖x.1.1‖ < 1/2 ∧ x.2 ∈ J}

lemma base_open : IsOpen (P.BaseDomain δ i) := by
  change IsOpen ({x : Base Y | ‖x.1.2‖ < 1} ∩ ({x | 3*rate ω δ i*‖x.1.1‖ < 1/2} ∩ Prod.snd ⁻¹' J))
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    ((isOpen_lt (by fun_prop) continuous_const).inter (F.openJ.preimage continuous_snd))

lemma domain_open : IsOpen (P.Domain δ i) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have he : x.1 ≠ 0 := by intro h; simpa [h] using hx.1.pos.trans hx.1.across
  exact ((continuousAt_fst.inv₀ he).tendsto.eventually hx.1.open).and
    (continuousAt_snd.tendsto.eventually (P.base_open.mem_nhds (show x.2 ∈ P.BaseDomain δ i from hx.2)))

omit P in
lemma blend_hol {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X} {u : ℕ → X → ℂ} {f : X → ℂ × ℂ}
    (hu : ∀ m, AnalyticAt ℂ (u m) x) (hf : AnalyticAt ℂ f x) (j : ℕ) :
    AnalyticAt ℂ (fun t => blend j (fun m => u m t) (f t)) x :=
  Finset.analyticAt_fun_sum _ (fun m _ => ((hu m).mul ((analyticAt_fst.comp hf).pow j)).mul ((analyticAt_snd.comp hf).pow _))

lemma entry_hol {x : Args Y} (hx : x ∈ P.Domain δ i) (j : ℕ) : AnalyticAt ℂ (P.entry i j) x := by
  refine blend_hol (u := fun m (x : Args Y) => P.piece i j m (x.1,x.2.2)) ?_ (analyticAt_fst.comp analyticAt_snd) j
  exact fun m => (P.piece_hol hx.1 hx.2.2.2 i j m).comp_of_eq (analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)) rfl

lemma packet_hol {x : Args Y} (hx : x ∈ P.Domain δ i) : AnalyticAt ℂ (P.packet i) x :=
  AnalyticSeries.on_open P.domain_open (geometric.summable.mul_left _)
    (fun j _ hx => P.entry_hol hx j) (fun j _ hx => (P.powers hx le_rfl).half j) _ hx

def jetDegree (i n j : ℕ) (x : Base Y) := blend j (fun m => P.jet i j m n x.2) x.1
def jetPacket (i n : ℕ) (x : Base Y) := ∑' j,P.jetDegree i n j x

lemma budget_eq (i j : ℕ) : P.budget i j = P.budget i 0 * rate ω 1 i^j := by
  simp only [budget,mult,pow_succ,pow_zero]; ring

lemma jetPowers {x : Base Y} (hx : x ∈ P.BaseDomain 1 i) (n : ℕ) :
    SumBound (Gevrey.major (P.budget i 0) P.speed n) (3*rate ω 1 i*‖x.1.1‖) (fun j => P.jetDegree i n j x) := by
  refine blends hx.1.le (P.rate_pos i).le hx.2.1.le fun j m => ?_
  refine (P.jet_bound hx.2.2 i j m n).trans_eq ?_
  rw [P.budget_eq i j]
  unfold Gevrey.major; ring

lemma jetDegree_hol {x : Base Y} (hx : x.2 ∈ J) (n j : ℕ) : AnalyticAt ℂ (P.jetDegree i n j) x :=
  blend_hol (u := fun m (x : Base Y) => P.jet i j m n x.2)
    (fun m => (P.jet_hol i j m n _ hx).comp_of_eq analyticAt_snd rfl) analyticAt_fst _

lemma jetPacket_hol (i n : ℕ) : AnalyticOnNhd ℂ (P.jetPacket i n) (P.BaseDomain 1 i) :=
  AnalyticSeries.on_open P.base_open (geometric.summable.mul_left _)
    (fun j _ hx => P.jetDegree_hol hx.2.2 n j) (fun j _ hx => (P.jetPowers hx n).half j)

def column (i : ℕ) : Relative.Column (P.BaseDomain 1 i) (P.jetPacket i) where
  C := 4*P.budget i 0
  K := P.speed
  pref := mul_nonneg (by norm_num) (P.budget_pos _ _)
  base := P.speed_pos.le
  hol n := P.jetPacket_hol _ _
  bound n _ hx := by
    refine (P.jetPowers hx n).price.trans ?_
    have hp := P.budget_pos i 0
    have hs := P.speed_pos
    unfold Gevrey.major
    linarith [show 0 ≤ P.budget i 0*P.speed^n*n.factorial by positivity]

end Scheme
end Rapid
end Hilbert16.Transfer.Cluster

