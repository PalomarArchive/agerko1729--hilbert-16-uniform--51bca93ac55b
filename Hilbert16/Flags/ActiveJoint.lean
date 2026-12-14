module

public import Hilbert16.Flags.NearOperation

@[expose] public section

/-! Joint regularity on the active bands, including all
parents that participate in an analytic operation. -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α : Type*} {β X Y I : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

namespace Moving
variable (T : L.Moving m A B U p drift) {ord : β × ℂ → Y} {h : q ≤ n+1}

def ActiveJoint (ord : β × ℂ → Y) (i : Fin (n+1)) (V : Point n Y → ℂ) :=
  ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ x in T.points 0 (T.active i δ), ContDiffAt ℝ 1 (T.loose V x.1) (x.2,ord x)

def ActiveJointRows (ord : β × ℂ → Y) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => T.ActiveJoint ord (top h) D.root ∧ ∀ t, ActiveJointRows ord (D.next t) ((Nat.le_succ _).trans h)

lemma JointRows.active {T : L.Moving m A B U p drift} {D : Tree n Y q} (hj : T.JointRows ord D h) :
    T.ActiveJointRows ord D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨tiny.mono (fun _ hd => hj.1.filter_mono (T.active_annulus _ _ hd)),fun t => ih (hj.2 t)⟩

lemma ActiveJointRows.delay {T : L.Moving m A B U p drift} {D : Tree n Y q} (hj : T.ActiveJointRows ord D h) (d : ℕ) :
    (T.delay d).ActiveJointRows ord D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    exact ⟨hj.1.mono (fun δ he => he.filter_mono (T.delay_le d 0 (T.active _ δ))),fun t => ih (hj.2 t)⟩

lemma ActiveJointRows.trim {T : L.Moving m A B U p drift} {D : Tree n Y q} (hj : T.ActiveJointRows ord D h) :
    T.ActiveJointRows ord D.trim h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨hj.1,fun t => ?_⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [Tree.trim_next_neg _ ht]; exact (T.joint_zero _).active
    · rw [Tree.trim_center]; exact ih (hj.2 _)
    rw [Tree.trim_next_pos _ ht]; exact hj.2 _

lemma active_joint_sum {P : Type*} (s : Finset P) {H : P → Tree n Y q}
    (hg : ∀ j ∈ s, T.ActiveJointRows ord (H j) h) : T.ActiveJointRows ord (Tree.sum s H) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,fun t => ih fun j hj => (hg j hj).2 t⟩
    filter_upwards [(eventually_all_finset s).mpr (fun j hj => (hg j hj).1)] with δ hδ
    filter_upwards [(eventually_all_finset s).mpr hδ] with x hx
    have he : T.loose (Tree.sum s H).root x.1 = fun z => ∑ j ∈ s, T.loose (H j).root x.1 z := by
      funext z
      simp only [Tree.sum_root,loose,Finset.sum_apply]
    rw [he]
    exact ContDiffAt.sum hx

lemma active_joint_product {D E : Tree n Y q} (hf : T.ActiveJointRows ord D h) (hg : T.ActiveJointRows ord E h) :
    T.ActiveJointRows ord (D.product E) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,fun t => T.active_joint_sum _ fun a _ => ih (hf.2 a.1) (hg.2 a.2)⟩
    filter_upwards [hf.1,hg.1] with δ hf hg
    filter_upwards [hf,hg] with x hf hg
    exact hf.mul hg

lemma active_joint_mixed {D : I → Tree n Y (q+1)} {E : Tree n Y q}
    (hf : ∀ j t, T.ActiveJointRows ord ((D j).next t) h) (hg : T.ActiveJointRows ord E h) (w : List I) (t : ℝ) :
    T.ActiveJointRows ord ((Tree.mixed D E w).next t) h := by
  induction w generalizing t with
  | nil =>
    change T.ActiveJointRows ord (if t=0 then E else 0) h
    split
    · exact hg
    exact (T.joint_zero h).active
  | cons i w ih =>
    have hd (s) : T.ActiveJointRows ord ((D i).increment.next s) h := by
      change T.ActiveJointRows ord (if s=0 then 0 else (D i).next s) h
      split
      · exact (T.joint_zero h).active
      exact hf i s
    exact T.active_joint_sum _ fun u _ => T.active_joint_product (hd u.1) (ih u.2)

variable [Fintype I] [DecidableEq I] {S : Set (I → ℂ)} {F : (I → ℂ) → ℂ} {D : I → Tree n Y q}

theorem active_joint_operation (hd : ∀ i, (D i).Clean) (hj : ∀ i, T.ActiveJointRows ord (D i) h)
    (hc : T.ActiveFeed ord S D h) (hf : AnalyticOnNhd ℂ F S) :
    T.ActiveJointRows ord (Tree.operation D hd F) h := by
  induction q generalizing F with
  | zero => trivial
  | succ q ih =>
    constructor
    · obtain ⟨K,hk,_,hv⟩ := hc.1
      filter_upwards [eventually_all.mpr (fun i => (hj i).1),hv] with δ hj hv
      filter_upwards [eventually_all.mpr hj,hv] with x hs hv
      exact ContDiffAt.comp (f := fun u i => T.loose (D i).root x.1 u) (x.2,ord x)
        ((hf _ (hk hv)).restrictScalars (𝕜 := ℝ)).contDiffAt (contDiffAt_pi.mpr hs)
    intro t
    exact T.active_joint_sum _ fun w _ => T.active_joint_mixed (fun j => (hj j).2)
      (ih _ (fun j => (hj j).2 0) hc.2 (analytic_divided hf w)) w t

end Moving
end Hilbert16.Flags.Layout
