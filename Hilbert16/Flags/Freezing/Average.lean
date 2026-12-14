module

public import Hilbert16.Flags.Freezing.SinceTree
public import Hilbert16.Flags.JetAverageRow

@[expose] public section

/-! The frozen ordinary parameters may be integrated over a compact
set. Stationarity ensures a single holomorphic integrand for all
parameters and a single cutoff cost bounds their errors. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N q : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K M A B U p e : ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}

open CompactJet
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
  {V : Set X} [CompactSpace V] (D : C(V,ℂ) →L[ℂ] ℂ)
  {G : Point n (Y × X) → ℂ} {P : RowFormula n (Y × X)}

omit [NormedSpace ℂ X] [NormedSpace ℝ X] [CompactSpace V] in
lemma frozen_mean_eq {f g : X → ℂ} (h : EqOn f g V) : mean D f = mean D g := by
  have he : (fun t : V => f t) = (fun t : V => g t) := funext fun t => h t.property
  unfold mean pool ODE.substitute
  simp only [Function.comp_def,ContinuousMap.coe_mk,he]

def RowFormula.average (P : RowFormula n (Y × X)) : RowFormula n Y :=
  ⟨Tree.meanRow D P.live,fun z => Tree.meanRow D (P.frozen (z.1,0))⟩

lemma FrozenAt.mean_reads
    (h : ∀ u ∈ V,L.FrozenAt (fun j => bg j ∘ Prod.fst) i G P N r C (z.1,z.2,u)) :
    ∀ᶠ w in 𝓝 (lowerPoint i z),∀ v,L.Balanced bg v → lowerPoint i v = w →
      Tree.meanRow D G v = Tree.meanRow D P.live w := by
  let Q := fun y : Point n (Y × X) => ∀ v,L.Balanced (fun j => bg j ∘ Prod.fst) v →
    lowerPoint i v = y → G v = P.live y
  let a := lowerPoint i z
  have hv : IsCompact V := isCompact_iff_compactSpace.mpr inferInstance
  have hh : ∀ᶠ w : Point n Y × X in 𝓝 a ×ˢ 𝓝ˢ V,Q (w.1.1,w.1.2,w.2) := by
    refine hv.mem_prod_nhdsSet_of_forall fun t ht => ?_
    rw [← nhds_prod_eq]
    have hw : ContinuousAt (fun w : Point n Y × X => (w.1.1,w.1.2,w.2)) (a,t) := by fun_prop
    exact hw.eventually (h t ht).reads
  have hu := eventually_prod_principal_iff.mp (hh.filter_mono (Filter.prod_mono le_rfl principal_le_nhdsSet))
  filter_upwards [hu] with w hw v hb he
  exact frozen_mean_eq D fun t ht => hw t ht (v.1,v.2,t) hb (congrArg (fun y => (y.1,y.2,t)) he)

lemma FrozenAt.average {w : ℂ} (hs : P.Stationary)
    (h : ∀ u ∈ V,L.FrozenAt (fun j => bg j ∘ Prod.fst) i G P N r (jetPrice i z w C) (z.1,z.2,u))
    (hm : L.Compensation i z (r/2) (jetPrice i z w (|C|+|(N+1)*‖D‖|))) :
    L.FrozenAt bg i (Tree.meanRow D G) (P.average D) N (r/2) (jetPrice i z w (|C|+|(N+1)*‖D‖|)) z := by
  let a := lowerPoint i z
  let Q := P.frozen (z.1,0)
  let H := (N+1)*‖D‖
  let v := 1+(z.1 i).re+costHeight i w
  have hv : 1 ≤ v := by unfold v;linarith [hm.nonneg,costHeight_nonneg i w]
  have h₁ (u) (hu : u ∈ V) : ContDiffAt ℝ N P.live (a.1,a.2,u) := (h u hu).smooth
  have h₂ (u) (hu : u ∈ V) : AnalyticAt ℂ Q (a.1,a.2,u) := by
    have hx := (h u hu).hol
    rw [hs] at hx
    exact hx
  have h₃ (u) (hu : u ∈ V) : P.live (a.1,a.2,u) = Q (a.1,a.2,u) := by
    have hx := (h u hu).agrees
    rw [hs] at hx
    exact hx
  have h₄ (u) (hu : u ∈ V) : jetSize N P.live (a.1,a.2,u) ≤ Real.exp (C*v) := by
    have hx := (h u hu).growth
    rw [jetPrice_mul hm.nonneg] at hx
    exact hx
  obtain ⟨U,hU,hd,hdom⟩ := JetDamped.majorant L i z r
  have h₅ (u) (hu : u ∈ V) : jetSize N (P.live-Q) (a.1,a.2,u) ≤ U := by
    have hx := (h u hu).error.changeOrd (a := z.2)
    rw [hs] at hx
    exact hdom _ hx
  have hg := jet_const_cost hv H
  have he : H*Real.exp (C*v) ≤ Real.exp (jetPrice i z w (|C|+|H|)*(1+(z.1 i).re)) := by
    rw [jetPrice_mul hm.nonneg,add_mul,Real.exp_add,mul_comm H]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) (zero_le_one.trans hv)))
      hg (by positivity) (Real.exp_pos _).le
  refine ⟨mean_reads D h,Tree.smooth_meanRow D h₁,analytic_meanRow D h₂,frozen_mean_eq D h₃,?_,?_⟩
  · refine le_trans ?_ he
    unfold H
    rw [mul_assoc]
    exact jetSize.bound fun k hk => Tree.bound_meanRow D (fun u hu => (h₁ u hu).of_le (by exact_mod_cast hk))
      (Real.exp_pos _).le (fun u hu => (jetSize.single _ _ hk).trans (h₄ u hu))
  have ht : H ≤ Real.exp (jetPrice i z w (|C|+|H|)*(1+(z.1 i).re)) := by
    rw [jetPrice_mul hm.nonneg]
    exact hg.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _))
      (zero_le_one.trans hv)))
  refine hm.absorb hd (jetSize.nonneg _ _ _) (le_trans ?_ (mul_le_mul_of_nonneg_right ht hU))
  unfold H
  rw [mul_assoc]
  exact jetSize.bound fun k hk => Tree.difference_meanRow D (fun u hu => (h₁ u hu).of_le (by exact_mod_cast hk))
    (fun u hu => (h₂ u hu).restrictScalars.contDiffAt) hU (fun u hu => (jetSize.single _ _ hk).trans (h₅ u hu))

variable [Nonempty V] {k : ℕ}

theorem FreezingSince.average (hf : L.FreezingSince k M (fun j => bg j ∘ Prod.fst) (J ×ˢ V) i G) :
    L.FreezingSince k M bg J i (Tree.meanRow D G) := by
  obtain ⟨P,hs,hP⟩ := hf
  have hv : IsCompact V := isCompact_iff_compactSpace.mpr inferInstance
  have : (𝓟 V).NeBot := principal_neBot_iff.mpr (nonempty_subtype.mp inferInstance)
  refine ⟨P.average D,fun _ _ => rfl,?_⟩
  intro A hA β m _ B U p T ord K ho
  filter_upwards [hP _ hA _ (ho.wide V hv),TestPath.small_parameters one_pos] with e hP he N
  obtain ⟨r,hr,C,hC⟩ := hP N
  let W := |C|+|(N+1)*‖D‖|
  refine ⟨r/2,half_pos hr,W,?_⟩
  filter_upwards [(T.every_wide V (O := T.active i e)).mp hC,T.priced (i := i) ord he k (half_pos hr) W]
    with x hx hm
  exact FrozenAt.average D hs hx hm

theorem FreezingSinceTree.average {E : Tree n (Y × X) q} {h : q ≤ n+1}
    (hf : L.FreezingSinceTree k M (fun j => bg j ∘ Prod.fst) (J ×ˢ V) E h) :
    L.FreezingSinceTree k M bg J (Tree.average D E) h := by
  induction E with
  | pair => trivial
  | step F I H ih => exact ⟨hf.1.average D,fun t => ih t (hf.2 t)⟩

theorem FreezingOnTree.average {E : Tree n (Y × X) q} {h : q ≤ n+1}
    (hf : L.FreezingOnTree M (fun j => bg j ∘ Prod.fst) (J ×ˢ V) E h) :
    L.FreezingOnTree M bg J (Tree.average D E) h := ((hf.since 0).average D).on

end Hilbert16.Flags.Layout
