module

public import Hilbert16.Interior.LinkBox
public import Hilbert16.Interior.LinkModel
public import Hilbert16.Interior.BridgeRadii

@[expose] public section

/-! # Independent long transfers with uniform analytic amplitude margins -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Normal
open Transfer
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} (B : Box Q n) {p : Q}

def keyCLM : Model.Point Q n →L[ℝ] Param (Base Q) (n+1) :=
  LinearMap.toContinuousLinearMap
    { toFun := key
      map_add' x y := by
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        ext i
        exact Fin.cases rfl (fun _ => rfl) i
      map_smul' c x := by
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        ext i
        exact Fin.cases rfl (fun _ => rfl) i }

def decode (H : Gauge (base B) p) (w : Param (Base Q) (n+1) × ℝ) := H.φ ((w.1.1.1,w.1.1.2.1),w.2)

abbrev Anchor (p : Q) : Param (Base Q) (n+1) := ((p,0,0),0,0)

structure Germ (p : Q) where
  H : Gauge (base B) p
  T : Passage (coordinates (Base Q)) (E B) (residual B H) (p,0,0)
  r : ℝ
  pos : 0 < r
  small : r ≤ T.ε
  analytic : AnalyticOnNhd ℝ (decode B H) (closedBall (Anchor p,0) r)
  d : ℝ
  positive : 0 < d
  narrow : d ≤ r
  start : ∀ v ∈ closedBall p d, ∀ z, |z| ≤ d → H.χ ((v,0),z) = z
  good : ∀ w ∈ closedBall ((p,(0:ℝ)),(0:ℝ)) d, H.Good w ∧ |H.χ w| ≤ r

theorem germ (h : AnalyticAt ℝ B.f (p,0,0)) (hr : Bridge.ordinary B) : Nonempty (Germ B p) := by
  obtain ⟨H⟩ := gauge (analytic_base B h)
  obtain ⟨T⟩ := passage (coordinates (Base Q)) (listed B hr) (fun t _ => analytic B H h t)
  have ha : AnalyticAt ℝ (decode B H) (Anchor p,0) := by
    have hg : AnalyticAt ℝ (fun w : Param (Base Q) (n+1) × ℝ => w.1.1) (Anchor p,0) := analyticAt_fst.comp analyticAt_fst
    exact H.forward.comp_of_eq (((analyticAt_fst.comp hg).prod (analyticAt_fst.comp (analyticAt_snd.comp hg))).prod
      analyticAt_snd) rfl
  obtain ⟨q,hq,he⟩ := Metric.eventually_nhds_iff.mp ha.eventually_analyticAt
  let r := min (q/2) T.ε
  have hr : 0 < r := lt_min (half_pos hq) T.pos
  have hi := H.start.self_of_nhds.2
  have hb := H.backward.continuousAt.abs.eventually_lt continuousAt_const (show |H.χ ((p,0),0)| < r by simpa [hi])
  have hc : ∀ᶠ w in 𝓝 ((p,(0:ℝ)),(0:ℝ)), H.χ ((w.1.1,0),w.2) = w.2 :=
    ((show ContinuousAt (fun w : Site Q => (w.1.1,w.2)) ((p,0),0) from
      continuousAt_fst.fst.prodMk continuousAt_snd).eventually H.start).mono fun _ h => h.2
  obtain ⟨a,ha,h⟩ := Metric.eventually_nhds_iff.mp (hc.and (H.near.and hb))
  let d := min (a/2) r
  have hd : 0 < d := lt_min (half_pos ha) hr
  have hj {w} (hw : w ∈ closedBall ((p,(0:ℝ)),(0:ℝ)) d) :=
    h ((mem_closedBall.mp hw).trans_lt ((min_le_left _ _).trans_lt (half_lt_self ha)))
  refine ⟨⟨H,T,r,hr,min_le_right _ _,fun _ hw =>
    he ((mem_closedBall.mp hw).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hq))),
    d,hd,min_le_right _ _,?_,fun _ hw => ⟨(hj hw).2.1,(hj hw).2.2.le⟩⟩⟩
  intro v hv z hz
  refine (hj (w := ((v,0),z)) ?_).1
  simpa [mem_closedBall,Prod.dist_eq,hd.le] using And.intro (mem_closedBall.mp hv) hz

variable {B} (A : Germ B p) {x : Model.Point Q n} {z : ℝ → ℝ}

theorem Germ.endpoint (hL : A.T.threshold < Model.slots 0 x) (hy : dist (key x) (Anchor p) ≤ A.d)
    (hz : Solves (B.model true).field x z) (hb : ∀ t ∈ Time, |z t| ≤ A.d) :
    let s := (A.T.endpoint (Model.slots 0 x) (key x)).re
    |s| ≤ A.r ∧ A.T.endpoint (Model.slots 0 x) (key x) = s ∧
      endpoint (B.model true).field x = decode B A.H (key x,s) := by
  let b := Model.slots 1 x
  let u := x.1.1
  let v := A.H.read u b z
  have hp : dist u p ≤ A.d ∧ |b| ≤ A.d ∧ |Model.slots 3 x| ≤ A.d := by
    simpa [u,b,key,Prod.dist_eq] using (small_param.mp hy).1
  have hg (t) (ht : t ∈ Time) : A.H.Good ((u,b*t),z t) ∧ |v t| ≤ A.r := by
    have hi : |b*t| ≤ A.d := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans hp.2.1
    apply A.good
    simpa [mem_closedBall,Prod.dist_eq] using And.intro (And.intro hp.1 hi) (hb _ ht)
  have hi : v 0 = (key x).2.2 := by
    simp only [v,Gauge.read,mul_zero]
    exact (A.start _ (mem_closedBall.mpr hp.1) _ (hb _ ⟨le_rfl,zero_le_one⟩)).trans hz.1
  have hE := A.T.read hL (hy.trans (A.narrow.trans A.small)) hi (fun t ht => by
    have h := (hg t ht).1
    have he := (hz.2 t ht).1
    rw [equation B A.H x t (z t) h] at he
    refine ⟨(hg t ht).2.trans A.small,?_⟩
    exact (A.H.motion b h he).congr_deriv (mul_div_cancel_right₀ _ h.active))
  have h₁ := hg 1 ⟨zero_le_one,le_rfl⟩
  simp only [hE,Complex.ofReal_re,hz.endpoint,true_and]
  refine ⟨h₁.2,?_⟩
  simpa [decode,key,v,Gauge.read,b,u] using h₁.1.right.self_of_nhds.symm

end Hilbert16.Interior.Links.Normal
