module

public import Hilbert16.Interior.BridgeCorners

@[expose] public section

/-! # Freezing the unused damping parameter in the box rules -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links
open Bridge
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {n : ℕ} (B : Box Q n) (b : Bool)

theorem substitute {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : P × Dulac.Plane → ℝ}
    (v : P → P) (h : ∀ u, AnalyticAt ℝ v u) (he : ∀ x, F (v x.1,x.2) = F x)
    {w : P × ℝ} (hw : (v w.1,w.2) ∈ valid F) : w ∈ valid F ∧ endpoint F w = endpoint F (v w.1,w.2) := by
  let z := solution F (v w.1,w.2)
  have hz := solves hw
  have hd : Solves F w z := by
    refine ⟨hz.1,fun t ht => ?_⟩
    obtain ⟨hd,ha⟩ := hz.2 _ ht
    refine ⟨hd.congr_deriv (he (w.1,t,z t)),?_⟩
    exact (ha.comp_of_eq (((h _).comp analyticAt_fst).prod analyticAt_snd) rfl).congr (.of_forall he)
  exact ⟨⟨z,hd⟩,hd.endpoint⟩

def trim (v : Args Q n) : Args Q n := (v.1,v.2.1,fun i => if i = 4 then 1 else v.2.2 i)

def freeze (x : Model.Point Q n) := (trim x.1,x.2)

theorem analytic_trim (v : Args Q n) : AnalyticAt ℝ trim v := by
  have ha : AnalyticAt ℝ (fun w : Args Q n => w.2.2) v := analyticAt_snd.comp analyticAt_snd
  refine analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod (AnalyticAt.pi fun i => ?_))
  split
  · exact analyticAt_const
  exact analyticAt_pi_iff.mp ha i

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
theorem same (v : Args Q n × Dulac.Plane) : (B.model b).field (trim v.1,v.2) = (B.model b).field v := by
  simp [Model.field,Model.tensor,Box.model,trim]

variable [FiniteDimensional ℝ Q] {B} {O : Domain Q} {K : Set Q} {ρ R : ℝ} (G : B.Kit O K ρ R)

theorem formula_freeze : Formula (univ : Set (Model.Point Q n)) freeze := by
  have h : Formula (univ : Set (Model.Point Q n)) (fun x => (trim x.1).2.2) := by
    apply Code.pi
    intro i
    unfold trim
    dsimp only
    split
    · exact Code.const _
    exact Code.first.snd.snd.proj i
  exact (Code.first.fst.pair (Code.first.snd.fst.pair h)).pair Code.second

def smallDom := (G.domain b).restrict (fun x => 2-Model.slots 4 x) (fun _ _ => analyticAt_const.sub (Model.analytic_slots 4 _))

omit [FiniteDimensional ℝ Q] in
theorem maps_freeze : MapsTo freeze (G.domain b).U (smallDom b G).U := by
  intro x hx
  obtain ⟨hm,hg,hb⟩ := (G.mem_domain b x).mp hx
  have hh := (Model.mem_domain O G.pos _).mp hm
  refine ⟨(G.mem_domain b _).mpr ⟨(Model.mem_domain O G.pos _).mpr ?_,hg,hb⟩,?_⟩
  · exact ⟨hh.1,hh.2.1,hh.2.2.1,zero_lt_one,hh.2.2.2.2⟩
  change 0 < (2:ℝ)-1
  norm_num

abbrev trimmed (hk : IsClosed K) : Atom :=
  ⟨space _,space ℝ,(smallDom b G).U,(smallDom b G).isOpen,endpoint (B.model b).field,
    (boxAtom G hk b).extension.mono (closure_mono inter_subset_left)⟩

theorem release {T : Set Atom} (hk : IsClosed K) (h : Allowed T (trimmed b G hk)) :
    Code T (G.domain b).U (endpoint (B.model b).field) := by
  have hf := (formula_freeze (Q := Q) (n := n)).widen (empty_subset T)
  have he := (Code.atom h).comp (hf.mono (subset_univ _)) (maps_freeze b G)
  refine he.congr (G.domain b).isOpen (fun w hw => ?_)
  have hv := (maps_freeze b G hw).1
  exact (substitute trim analytic_trim (same B b) (G.solves b (Model.domain_sub O G.subset G.pos hv.1.1))).2.symm

end Hilbert16.Interior.Links
