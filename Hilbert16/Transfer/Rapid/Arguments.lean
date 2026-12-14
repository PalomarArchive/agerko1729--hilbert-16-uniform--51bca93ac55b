module

public import Hilbert16.Transfer.Rapid.Hold
public import Hilbert16.Transfer.Rapid.Columns

@[expose] public section

/-! The rescaled damping and inverse slow clock are
convergent monomial inputs once the slow level is reached. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster (PhaseLimit)
open Cluster.Residue (Grid)
variable {t : Fin (n+1)}

open Moving
variable {q : Fin (n+1)} {a b : ℕ}

open Cluster.Rapid
variable {I' : Type*} {M' : Cluster.Letters I'} {F' : Cluster.Family M' J}
  {C D : ℝ}

def baseAt (x : Point n Y) := (amps P.R.ω (P.W x),x.2)
def shiftedVector := P.vector-(2:ℝ) • L.coeff P.s

lemma shifted_head : Head P.shiftedVector P.s := by
  have he (k) (hk : P.s ≤ k) : P.shiftedVector k=P.vector k := by
    have hz : L.coeff P.s k = 0 := by_contra fun hv => (not_le.mpr ((L.coeff_le_child hv).trans_lt (L.child_lt P.dep))) hk
    simp [shiftedVector,hz]
  exact ⟨(he _ le_rfl).symm ▸ P.vector_head.1,fun k hk => (he k hk.le).trans (P.vector_head.2 k hk)⟩

lemma charged_plain (hi : P.s ≤ i) :
    (P.book i).Plain J (L.proper bg) (fun x => x.1 P.s^2*P.damp x) (fun _ => 0) := by
  let v : Slot P.vectors i := ⟨.inr true,P.s,hi,P.shifted_head⟩
  have hf : AnalyticOnNhd ℂ (fun y => Complex.exp (2*bg P.s y-(P.R.ω:ℂ)*P.E.a y)) J := fun _ hy =>
    ((analyticAt_const.mul (V.analytic _ _ hy)).sub (analyticAt_const.mul (P.E.analytic _ hy))).cexp
  refine ((Catalogue.Plain.coord (V := L.proper bg) (C := P.book i) v).mul (.ord hf)).congr ?_ (by simp)
  intro x hx
  change Catalogue.word i (exponent i P.shiftedVector) x * _ = _
  have hw : Through P.shiftedVector i := ⟨P.s,hi,P.shifted_head⟩
  rw [word_full hw.support,← Complex.exp_add,hx _ P.dep,← Complex.exp_nat_mul,damp,Cluster.Family.Small.damping,← Complex.exp_add]
  simp only [shiftedVector,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_mul,
    sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,P.vector_sum]
  congr 1; push_cast; ring

variable [l.NeBot]

lemma slow_unit_plain (hi : L.child P.s ≤ i) :
    (P.book i).Plain J (L.proper bg) (fun x => P.W x/x.1 P.s) (fun _ => P.σ) :=
  (P.partial_plain P.E P.σ P.dep P.lt.le le_rfl).congr
    (fun _ hx => P.E.complete P.dep P.lt.le hi P.σ ((hx _ P.dep).symm ▸ Complex.exp_ne_zero _)) (fun _ => rfl)

lemma slow_read : (P.book (prev P.s)).Reads J (L.proper bg) P.W := by
  have hi := le_prev (L.child_lt P.dep)
  refine ((Catalogue.Reads.plain (P.slow_unit_plain hi)).mul (P.height_read P.dep hi)).congr fun x hx => ?_
  exact div_mul_cancel₀ _ ((hx _ P.dep).symm ▸ Complex.exp_ne_zero _)

lemma base_plain (hi : P.s ≤ i) {g : Scheme.Base Y → ℂ} (hg : ∀ y ∈ J, AnalyticAt ℂ g (0,y)) :
    (P.book i).Plain J (L.proper bg) (fun x => g (P.baseAt x)) (fun y => g (0,y)) := by
  have hu := (L.child_lt P.dep).le.trans hi
  have hv := P.slow_unit_plain hu
  have h₁ : (P.book i).Plain J (L.proper bg) (fun x => (P.baseAt x).1.1) (fun _ => 0) := by
    refine ((hv.mul hv).mul (P.charged_plain hi)).congr ?_ (by simp)
    intro x hx
    have hn : x.1 P.s ≠ 0 := (hx _ P.dep).symm ▸ Complex.exp_ne_zero _
    change (P.W x/x.1 P.s)*(P.W x/x.1 P.s)*(x.1 P.s^2*P.damp x) = P.W x^2*P.damp x
    field_simp
  have h₂ : (P.book i).Plain J (L.proper bg) (fun x => (P.baseAt x).1.2) (fun _ => 0) := by
    refine ((hv.inv (by simp [P.slow.ne'])).mul (P.inv_plain P.dep hu)).congr ?_ (by simp)
    intro x hx
    have hn : x.1 P.s ≠ 0 := (hx _ P.dep).symm ▸ Complex.exp_ne_zero _
    change (P.W x/x.1 P.s)⁻¹*(x.1 P.s)⁻¹=(P.W x)⁻¹
    rw [inv_div,div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hn,one_mul]
  obtain ⟨A,hA,ha,h₁⟩ := h₁
  obtain ⟨B,hB,hb,h₂⟩ := h₂
  refine ⟨fun z => g ((A z,B z),z.1),fun _ hy => (hg _ hy).comp_of_eq
    (((hA _ hy).prod (hB _ hy)).prod analyticAt_fst) (by rw [ha,hb]; rfl),?_,?_⟩
  · intro y; dsimp only; rw [ha,hb]; rfl
  intro x hx
  dsimp only
  rw [← h₁ x hx,← h₂ x hx]
  rfl

end SmallSlope
end Hilbert16.Flags.Layout
