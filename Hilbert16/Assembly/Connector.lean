module

public import Hilbert16.Assembly.Mismatch
public import Hilbert16.Connectors

@[expose] public section

/-!
# The connector datum for the cyclic system

Each coefficient of the normalized equation and the positive
radius are independent auxiliary coordinates, with equations
fixing their values. Strict inequalities keep all evaluations
in the smaller real analytic box.
-/

namespace Hilbert16.Assembly

open Dulac Set Filter Function Connector
open scoped Topology

noncomputable section

variable {d : ℕ} (A : Transfer d)

def side (b : Bool) : Data d →L[ℝ] Coeff d :=
  if b then ContinuousLinearMap.fst ℝ _ _ else ContinuousLinearMap.snd ℝ _ _

def proj (i : Bool × Mon d) : Data d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i.2).comp (side i.1)

def coeffBox : Domain (Data d) :=
  Domain.all fun i : Bool × Mon d =>
    Domain.whole.restrict (fun c => (A.radius/2)^2 - (proj i c)^2)
      (fun x _ => analyticAt_const.sub (((proj i).analyticAt x).fun_pow _))

theorem mem_coeffBox (c : Data d) : c ∈ (coeffBox A).U ↔ ‖c‖ < A.radius/2 := by
  have hp := half_pos A.pos
  have h (y : ℝ) : 0 < (A.radius/2)^2-y^2 ↔ ‖y‖ < A.radius/2 := by
    rw [sub_pos,Real.norm_eq_abs,← sq_abs y,sq_lt_sq₀ (abs_nonneg _) hp.le]
  rw [coeffBox,Domain.mem_all,Prod.norm_def,max_lt_iff,pi_norm_lt_iff hp,pi_norm_lt_iff hp]
  constructor
  · intro H
    exact ⟨fun i => (h _).mp (H (true,i)).2,fun i => (h _).mp (H (false,i)).2⟩
  rintro ⟨h₁,h₂⟩ ⟨b,i⟩
  refine ⟨mem_univ _,(h _).mpr ?_⟩
  cases b
  · exact h₂ i
  exact h₁ i

abbrev Aux (d : ℕ) (Z : Type) := Data d × ℝ × Z

variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  (pr : P →L[ℝ] Data d) (l : Label)

def ends : Ends →L[ℝ] Ends :=
  ((frame l).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((frame l).comp (ContinuousLinearMap.snd ℝ _ _))

theorem onto_ends : Surjective (ends l) := by
  rintro ⟨u,v⟩
  obtain ⟨a,ha⟩ := (frame_bijective l).2 u
  obtain ⟨b,hb⟩ := (frame_bijective l).2 v
  exact ⟨(a,b),Prod.ext ha hb⟩

abbrev CArgs (P Z : Type) (d : ℕ) := P × Ends × Aux d Z

def params : CArgs P Z d →L[ℝ] Data d × Ends :=
  (pr.comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((ends l).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

def auxValue (v : Data d × Ends) : Aux d Z :=
  (normalize v.1 v.2.1 (size v.2.1 v.2.2),size v.2.1 v.2.2,0)

def connectorDom : Domain (CArgs P Z d) :=
  let k := params (Z := Z) pr l
  let D := (coeffBox A).pull (fun v : CArgs P Z d => v.2.2.1)
    (fun _ => analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd))
  let D := D.restrict (fun v => val (k v).1.1 (k v).2.1) (fun x _ =>
    (analytic_val _).comp (((analyticAt_fst.comp analyticAt_fst).prod
      (analyticAt_fst.comp analyticAt_snd)).comp (k.analyticAt x)))
  D.restrict (fun v => (k v).2.2.1 - (k v).2.1.1) (fun x _ =>
    (((analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).sub
      (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_snd))).comp (k.analyticAt x)))

theorem mem_connectorDom (v : CArgs P Z d) : v ∈ (connectorDom A pr l).U ↔
    ‖v.2.2.1‖ < A.radius/2 ∧ 0 < val (pr v.1).1 (frame l v.2.1.1) ∧
      (frame l v.2.1.1).1 < (frame l v.2.1.2).1 := by
  change (v.2.2.1 ∈ (coeffBox A).U ∧ 0 < val (pr v.1).1 (frame l v.2.1.1)) ∧
    0 < (frame l v.2.1.2).1 - (frame l v.2.1.1).1 ↔ _
  rw [mem_coeffBox,and_assoc,sub_pos]

def connectorEqn (v : CArgs P Z d) : Aux d Z × ℝ :=
  let e := params pr l v
  let z := v.2.2
  (z - auxValue e,e.2.1.2 + z.2.1 * A.z ((z.1,0),1) - e.2.2.2)

theorem analytic_connectorEqn :
    AnalyticOnNhd ℝ (connectorEqn (Z := Z) A pr l) (connectorDom A pr l).U := by
  intro x hx
  obtain ⟨hb,hv,hw⟩ := (mem_connectorDom A pr l x).mp hx
  let k := params (Z := Z) pr l
  have hg : AnalyticAt ℝ (auxValue (Z := Z)) (k x) :=
    (analytic_data (x := k x) hv hw).prod (((analytic_size (x := (k x).2) hw).comp analyticAt_snd).prod
      analyticAt_const)
  have h : ‖((x.2.2.1,0):Data d × ℝ)‖ < A.radius := by
    rw [Prod.norm_def]
    exact max_lt (hb.trans (half_lt_self A.pos)) (by simpa using A.pos)
  have ht := A.analytic _ h 1 (right_mem_Icc.mpr zero_le_one)
  have he := analyticAt_snd.comp (k.analyticAt x)
  have hz : AnalyticAt ℝ (fun v : CArgs P Z d => v.2.2) x := analyticAt_snd.comp analyticAt_snd
  have hT : AnalyticAt ℝ (fun v : CArgs P Z d => A.z ((v.2.2.1,0),1)) x :=
    ht.comp_of_eq (((analyticAt_fst.comp hz).prod analyticAt_const).prod analyticAt_const) rfl
  exact (hz.sub (hg.comp (k.analyticAt x))).prod
    (((analyticAt_snd.comp (analyticAt_fst.comp he)).add
      ((analyticAt_fst.comp (analyticAt_snd.comp hz)).mul hT)).sub (analyticAt_snd.comp (analyticAt_snd.comp he)))

def connector : Rule P (Aux d Z) :=
  ⟨connectorDom A pr l,connectorEqn A pr l,analytic_connectorEqn A pr l⟩

def forward (l : Label) (p : Data d) : Set Plane :=
  {z | 0 < val p.1 (frame l z)}

theorem open_forward (l : Label) (p : Data d) : IsOpen (forward l p) :=
  isOpen_lt continuous_const (continuous_iff_continuousAt.mpr
    fun _ => (analytic_val_at _ _).continuousAt.comp ((frame l).continuous.continuousAt))

theorem match_of_runs {p : Data d} {V : Plane → Plane} {q e : Plane}
    (hV : ∀ t, Connector.system p (frame l t) = frame l (V t))
    (ha : admissible A p (frame l q) (frame l e)) (h : Surface.Runs V (forward l p) q e) :
    residual A p (frame l q) (frame l e) = 0 := by
  obtain ⟨T,γ,hT,rfl,rfl,hd⟩ := h
  apply exact_match (γ := frame l ∘ γ) A hT _ (fun t ht => (hd t ht).2) ha
  intro t ht
  change HasDerivAt _ (Connector.system p (frame l (γ t))) t
  rw [hV]
  exact (frame l).hasFDerivAt.comp_hasDerivAt t (hd t ht).1

theorem physical_connector (p : P) {V : Plane → Plane} (q e : Plane)
    (hV : ∀ t, Connector.system (pr p) (frame l t) = frame l (V t))
    (ha : admissible A (pr p) (frame l q) (frame l e))
    (h : Surface.Runs V (forward l (pr p)) q e) :
    ∃ u : Aux d Z, Nonempty (Physical (connector A pr l) p V (q,e) u) := by
  let u : Aux d Z := auxValue (pr p,ends l (q,e))
  let U := forward l (pr p)
  let R := fun x : Ends => residual A (pr p) x.1 x.2
  have hR : AnalyticAt ℝ R (ends l (q,e)) := (analytic_residual A (x := (pr p,frame l q,frame l e)) ha
    ).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hreg : fderiv ℝ (R ∘ ends l) (q,e) ≠ 0 := by
    intro he
    rw [(hR.differentiableAt.hasFDerivAt.comp _ (ends l).hasFDerivAt).fderiv] at he
    apply residual_regular A (pr p) ha
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := onto_ends l v
    exact DFunLike.congr_fun he w
  refine ⟨u,⟨⟨(mem_connectorDom A pr l _).mpr ⟨ha.2.2,ha.1,ha.2.1⟩,sub_self u,?_,
    U,open_forward _ _,h,R ∘ ends l,hR.comp ((ends l).analyticAt _),hreg,?_,?_⟩⟩⟩
  · change Surjective (fderiv ℝ (fun a => a - u) u)
    have he : fderiv ℝ (fun a => a - u) u = ContinuousLinearMap.id ℝ _ :=
      ((hasFDerivAt_id (𝕜 := ℝ) u).sub_const u).fderiv
    rw [he]
    exact surjective_id
  · apply Eventually.of_forall
    intro y hy
    have he : y.2 = auxValue (pr p,ends l y.1) := sub_eq_zero.mp hy
    change (ends l y.1).1.2 + y.2.2.1 * A.z ((y.2.1,0),1) - (ends l y.1).2.2 = _
    rw [he]
    rfl
  have ht : Tendsto (fun y : Ends => (pr p,ends l y)) (𝓝 (q,e)) (𝓝 (pr p,frame l q,frame l e)) :=
    (continuousAt_const.prodMk (ends l).continuous.continuousAt).tendsto
  filter_upwards [ht.eventually (near_admissible A ha)] with y hy hm
  exact match_of_runs A l hV hy hm

end
end Hilbert16.Assembly
