module

public import Hilbert16.Flags.TransferFamily

@[expose] public section

/-! Joint regularity of all mixed transitions in an analytic substitution. -/

noncomputable section
open Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α : Type*} {β X Y I : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

namespace Moving
variable (T : L.Moving m A B U p drift) {ord : β × ℂ → Y} {h : q ≤ n+1}

lemma joint_zero (h : q ≤ n+1) : T.JointRows ord 0 h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨Eventually.of_forall fun _ => contDiffAt_const,fun _ => ih _⟩

lemma joint_sum {P : Type*} (s : Finset P) {H : P → Tree n Y q}
    (hg : ∀ j ∈ s, T.JointRows ord (H j) h) : T.JointRows ord (Tree.sum s H) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,fun t => ih fun j hj => (hg j hj).2 t⟩
    filter_upwards [(eventually_all_finset s).mpr (fun j hj => (hg j hj).1)] with x hx
    have he : T.loose (Tree.sum s H).root x.1 = fun z => ∑ j ∈ s, T.loose (H j).root x.1 z := by
      funext z
      simp only [Tree.sum_root,loose,Finset.sum_apply]
    rw [he]
    exact ContDiffAt.sum hx

lemma joint_product {D E : Tree n Y q} (hf : T.JointRows ord D h) (hg : T.JointRows ord E h) :
    T.JointRows ord (D.product E) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,fun t => T.joint_sum _ fun a _ => ih (hf.2 a.1) (hg.2 a.2)⟩
    filter_upwards [hf.1,hg.1] with x hf hg
    exact hf.mul hg

lemma joint_mixed {D : I → Tree n Y (q+1)} {E : Tree n Y q}
    (hf : ∀ j t, T.JointRows ord ((D j).next t) h) (hg : T.JointRows ord E h) (w : List I) (t : ℝ) :
    T.JointRows ord ((Tree.mixed D E w).next t) h := by
  induction w generalizing t with
  | nil =>
    change T.JointRows ord (if t=0 then E else 0) h
    split
    · exact hg
    exact T.joint_zero h
  | cons i w ih =>
    have hd (s) : T.JointRows ord ((D i).increment.next s) h := by
      change T.JointRows ord (if s=0 then 0 else (D i).next s) h
      split
      · exact T.joint_zero h
      exact hf i s
    exact T.joint_sum _ fun u _ => T.joint_product (hd u.1) (ih u.2)

variable [Fintype I] [DecidableEq I] {S : Set (I → ℂ)} {F : (I → ℂ) → ℂ} {D : I → Tree n Y q}

theorem joint_operation (hd : ∀ i, (D i).Clean) (hj : ∀ i, T.JointRows ord (D i) h)
    (hc : T.CompactFeed ord S D h) (hf : AnalyticOnNhd ℂ F S) :
    T.JointRows ord (Tree.operation D hd F) h := by
  induction q generalizing F with
  | zero => trivial
  | succ q ih =>
    constructor
    · obtain ⟨K,hk,_,hv⟩ := hc.1
      filter_upwards [eventually_all.mpr (fun i => (hj i).1),hv] with x hs hv
      exact ContDiffAt.comp (f := fun u i => T.loose (D i).root x.1 u) (x.2,ord x)
        ((hf _ (hk hv)).restrictScalars (𝕜 := ℝ)).contDiffAt (contDiffAt_pi.mpr hs)
    intro t
    exact T.joint_sum _ fun w _ => T.joint_mixed (fun j => (hj j).2)
      (ih _ (fun j => (hj j).2 0) hc.2 (analytic_divided hf w)) w t

end Moving

variable [NormedSpace ℂ Y] [Fintype I] [DecidableEq I] {bg : Fin (n+1) → Y → ℂ} {J : Set Y}
  {F : (I → ℂ) → ℂ} {D : I → Tree n Y (n+1)}

theorem Family.operation (hd : ∀ i, L.Family bg J (D i)) (hf : ∀ y ∈ J, AnalyticAt ℂ F (Tree.tipFeed D y)) :
    L.Family bg J (Tree.operation D (fun i => (hd i).clean) F) := by
  let S := {u | AnalyticAt ℂ F u}
  have hs : IsOpen S := isOpen_analyticAt ℂ F
  have ht : MapsTo (Tree.tipFeed D) J S := hf
  have ha : AnalyticOnNhd ℂ F S := fun _ h => h
  have hc := eventually_all.mpr fun i => (hd i).concentrates
  have hk : ∀ᶠ A in atTop, L.CompactAll A bg J S D le_rfl := hc.mono fun _ h => ConcentratesAll.compact h (fun i => (hd i).tree.legal) ht hs
  refine ⟨Certified.operation (fun i => (hd i).tree) _ ht hk ha,Tree.operation_clean _ _ _,?_,?_,?_⟩
  · exact hc.mono fun _ h => ConcentratesAll.operation h _ (fun y hy => (hf y hy).continuousAt)
  · filter_upwards [eventually_all.mpr (fun i => (hd i).joint),hk] with A hj hk
    intro β m _ B U p T ord K hi
    exact T.joint_operation _ (fun i => hj i T hi) (hk T hi) ha
  filter_upwards [eventually_all.mpr (fun i => (hd i).outer),hk] with A hj hk
  intro β m _ B U p T ord K hi
  obtain ⟨V,hv,_,he⟩ := (hk T hi).1
  change ∀ᶠ x in T.points 0 (T.annulus (Fin.last n)), Tree.feed D (T.point ord x) ∈ V at he
  rw [T.annulus_last] at he
  rw [Tree.operation_root]
  filter_upwards [he,eventually_all.mpr (fun i => hj i T hi)] with x hx hf
  exact (ha _ (hv hx)).comp_of_eq (AnalyticAt.pi hf) rfl

end Hilbert16.Flags.Layout
