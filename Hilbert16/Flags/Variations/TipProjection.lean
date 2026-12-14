module

public import Hilbert16.Flags.ProfileRows

@[expose] public section

/-! At the ordinary end of a solved graph all differentials are
complex linear. Projection to the tangent space is then exact. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Response GraphTangent
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
    (L : Layout f l n) (bg : Fin (n+1) → (ι → ℂ) → ℂ)
    {P : Profile n ι} {v w y : ι → ℂ} {c : ℂ}
local notation "Y" => (ι → ℂ)

def tipMap (y : Y) : Profile n ι → Y →ₗ[ℂ] Y
  | .empty => LinearMap.id
  | .step P v D =>
    let A := tipMap y P
    let B := (fderiv ℂ D.centerValue y).toLinearMap.comp A
    A - B.smulRight ((B v)⁻¹ • A v)

lemma tipMap_apply (P : Profile n ι) (y v : Y) :
    P.tipMap y v = (P.motion L bg v).tip y := by
  induction P generalizing v with
  | empty => rfl
  | step P a D ih =>
    change P.tipMap y v - ((fderiv ℂ D.centerValue y) (P.tipMap y v)) •
      (((fderiv ℂ D.centerValue y) (P.tipMap y a))⁻¹ • P.tipMap y a) = _
    rw [ih,ih,← mul_smul];rfl

def OnTip (y w : Y) : Profile n ι → Prop
  | .empty => True
  | .step P v D => OnTip y w P ∧ (P.motion L bg v).partialTip D y ≠ 0 ∧
    fderiv ℂ D.centerValue y w = 0

variable {L bg}

theorem OnTip.project (h : P.OnTip L bg y w) (hw : w-v ∈ P.offsets) :
    w = P.tipMap y v := by
  induction P generalizing v with
  | empty => exact sub_eq_zero.mp hw
  | step P a D ih =>
    obtain ⟨hp,hn,hz⟩ := h
    obtain ⟨t,ht⟩ := hw
    have hu := ih hp (v:=v+t • a) (by rwa [sub_add_eq_sub_sub])
    rw [map_add,map_smul] at hu
    let A := P.tipMap y
    let B := fderiv ℂ D.centerValue y
    have hn' : B (A a) ≠ 0 := by
      change B (P.tipMap y a) ≠ 0
      rw [tipMap_apply L bg];exact hn
    have he : B (A v) + t*B (A a) = 0 := by
      rw [hu,map_add,map_smul] at hz
      exact hz
    have he' : t = -(B (A v) * (B (A a))⁻¹) := by
      rw [← neg_mul,← div_eq_mul_inv,eq_div_iff hn']
      exact eq_neg_of_add_eq_zero_right he
    change w = A v - B (A v) • ((B (A a))⁻¹ • A a)
    rw [hu,he',neg_smul,mul_smul,sub_eq_add_neg]

theorem OnTip.motion (h : P.OnTip L bg y w) (hw : w-c • v ∈ P.offsets) :
    w = c • (P.motion L bg v).tip y := by
  rw [h.project hw,map_smul,tipMap_apply L bg]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ι → ℂ} {t : E} {a : ι → ℂ} {D : Tree n (ι → ℂ) (n+1)}

theorem OnTip.extend (d : E) (h : P.OnTip L bg (g t) (fderiv ℝ g t d))
    (hn : (P.motion L bg a).partialTip D (g t) ≠ 0)
    (ha : DifferentiableAt ℂ D.centerValue (g t)) (hg : DifferentiableAt ℝ g t)
    (hz : ∀ᶠ z in 𝓝 t,D.centerValue (g z) = 0) :
    (P.step a D).OnTip L bg (g t) (fderiv ℝ g t d) := by
  refine ⟨h,hn,?_⟩
  have hh := (ha.hasFDerivAt.restrictScalars ℝ).comp t hg.hasFDerivAt
  have he : D.centerValue ∘ g =ᶠ[𝓝 t] fun _ => 0 := hz
  have hv := hh.fderiv
  rw [he.fderiv_eq,fderiv_const_apply] at hv
  exact congrArg (fun A : E →L[ℝ] ℂ => A d) hv.symm

omit [Fintype ι] in
lemma zero_branch_eq (h : D.Clean) (x : Point n Y) :
    (D.centralBranch 0).root x = D.centerValue x.2 := by
  rw [← D.centralBranch_value (k:=0) (Nat.zero_le _)]
  have hc := h.branch (k:=0) (Nat.zero_le _)
  generalize D.centralBranch 0 = U at hc ⊢
  cases U with
  | pair F =>
    change F (Tree.sign x) x.2 = F true x.2
    cases Tree.sign x with
    | true => rfl
    | false => exact congrFun hc x.2

theorem OnTip.of_solves {r : E → Point n (ι → ℂ)} (d : E)
    (h : P.OnTip L bg (r t).2 (fderiv ℝ (Prod.snd ∘ r) t d))
    (hn : (P.motion L bg a).partialTip D (r t).2 ≠ 0) (hd : D.Clean)
    (ha : DifferentiableAt ℂ D.centerValue (r t).2) (hg : DifferentiableAt ℝ (Prod.snd ∘ r) t)
    (hz : ∀ᶠ z in 𝓝 t,(P.step a D).solves 0 (r z)) :
    (P.step a D).OnTip L bg (r t).2 (fderiv ℝ (Prod.snd ∘ r) t d) := by
  apply h.extend (g:=Prod.snd ∘ r) d hn ha hg
  exact hz.mono fun u hu => (zero_branch_eq hd (r u)).symm.trans hu.2

end Hilbert16.Flags.Layout.Profile


