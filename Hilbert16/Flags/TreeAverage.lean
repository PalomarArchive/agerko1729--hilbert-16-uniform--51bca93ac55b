module

public import Hilbert16.Flags.Wide
public import Hilbert16.Flags.FamilyAverage
public import Hilbert16.Transfer.One.Action

@[expose] public section

/-! Averaging every coefficient function retains the entire exponent support. -/

noncomputable section
open Set Filter Topology
namespace Hilbert16.Transfer.Tree
open CompactJet
variable {n q : ℕ} {Y X : Type} [NormedAddCommGroup X] {S : Set X}
  (M : C(S,ℂ) →L[ℂ] ℂ)

def meanRow (V : Point n (Y × X) → ℂ) (x : Point n Y) :=
  mean M fun t => V (x.1,x.2,t)

def average {q : ℕ} : Tree n (Y × X) q → Tree n Y q
  | .pair f => .pair fun σ y => mean M fun t => f σ (y,t)
  | .step V I H => .step (meanRow M V) I (fun t => average (H t))

variable (D : Tree n (Y × X) q)
@[simp] lemma average_zero : average M (0 : Tree n (Y × X) q) = 0 := by
  induction q with
  | zero =>
    rw [zero_tip,zero_tip]
    unfold tip
    rw [average]
    congr 1; funext σ y; exact mean_zero M
  | succ q ih =>
    rw [zero_step,average,zero_step,ih]
    congr 1; funext x; exact mean_zero M

lemma average_root : (average M D).root = meanRow M D.root := by cases D <;> rfl

lemma average_array (w : List ℝ) (y : Y) :
    (average M D).array w y = mean M (fun t => D.array w (y,t)) := by
  induction D generalizing w with
  | pair f => cases w with
    | nil => rfl
    | cons => exact (mean_zero M).symm
  | step V I H ih => cases w with
    | nil => exact (mean_zero M).symm
    | cons t w => exact ih t w

lemma average_center (y : Y) :
    (average M D).centerValue y = mean M (fun t => D.centerValue (y,t)) := by
  rw [center_array,center_array,average_array]

variable {D}
lemma Clean.average (h : D.Clean) : (average M D).Clean := by
  induction D with
  | pair f =>
    change f false = f true at h
    change (fun y => mean M fun t => f false (y,t)) = _
    rw [h]; rfl
  | step V S H ih => exact ⟨h.1,ih 0 h.2⟩

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℂ X] [CompactSpace S] {J : Set Y}

theorem Legal.average (h : D.Legal (J ×ˢ S)) : (average M D).Legal J := by
  induction D with
  | pair f => exact fun σ y hy => analytic_mean M fun t ht => h σ _ ⟨hy,ht⟩
  | step V I H ih =>
    refine ⟨?_,fun t => ih t (h.2 t)⟩
    intro t ht
    change Tree.average M (H t) = 0
    rw [h.1 t ht,average_zero]

end Hilbert16.Transfer.Tree

namespace Hilbert16.Flags.Layout.Moving
open Transfer CompactJet
variable {α : Type*} {β X Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift) {i : Fin (n+1)}

def loose (V : Point n Y → ℂ) (b : β) (x : ℂ × Y) := V (fun i => T.Z i (b,x.1),x.2)

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def Joint (ord : β × ℂ → Y) (i : Fin (n+1)) (V : Point n Y → ℂ) :=
  ∀ᶠ x in T.points 0 (T.zone i), ContDiffAt ℝ 1 (T.loose V x.1) (x.2,ord x)

def JointRow (ord : β × ℂ → Y) (i : Fin (n+1)) (V : Point n Y → ℂ) :=
  ∀ᶠ x in T.points 0 (T.annulus i), ContDiffAt ℝ 1 (T.loose V x.1) (x.2,ord x)

lemma Joint.row {T : L.Moving m A B U p drift} {ord : β × ℂ → Y} {V : Point n Y → ℂ}
    (h : T.Joint ord i V) : T.JointRow ord i V :=
  h.filter_mono (T.annulus_zone _ _)

def JointRows (ord : β × ℂ → Y) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => T.JointRow ord (top h) D.root ∧ ∀ t, JointRows ord (D.next t) ((Nat.le_succ _).trans h)

variable [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set X} [CompactSpace S]
  (M : C(S,ℂ) →L[ℂ] ℂ) {ord : β × ℂ → Y} {V : Point n (Y × X) → ℂ}

omit [CompactSpace S] in
lemma joint_wide (hv : (T.wide S).JointRow (pairOrd ord) i V) :
    ∀ᶠ x in T.points 0 (T.annulus i), ∀ t ∈ S, ContDiffAt ℝ 1 (T.loose V x.1) (x.2,ord x,t) :=
  (T.every_wide S (O := T.annulus i)).mp hv

lemma joint_mean (hv : (T.wide S).JointRow (pairOrd ord) i V) :
    T.JointRow ord i (Tree.meanRow M V) := by
  filter_upwards [T.joint_wide hv] with x hx
  let f : (ℂ × Y) × X → ℂ := fun w => T.loose V x.1 (w.1.1,w.1.2,w.2)
  have hf (t) (ht : t ∈ S) : ContDiffAt ℝ 1 f ((x.2,ord x),t) :=
    ContDiffAt.comp (f := fun w : (ℂ × Y) × X => (w.1.1,w.1.2,w.2)) ((x.2,ord x),t) (hx t ht)
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))
  exact smooth_mean M hf

lemma joint_average {D : Tree n (Y × X) q} {h : q ≤ n+1}
    (hv : (T.wide S).JointRows (pairOrd ord) D h) : T.JointRows ord (D.average M) h := by
  induction D with
  | pair => trivial
  | step V I H ih => exact ⟨T.joint_mean M hv.1,fun t => ih t (hv.2 t)⟩

variable [NormedSpace ℂ Y] [NormedSpace ℂ X] [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ X]
  {K J : Set Y}

omit [NormedSpace ℂ X] [IsScalarTower ℝ ℂ X] [CompactSpace S] in
lemma joint_path (T : L.Moving m A B U p) [m.NeBot] [CompleteSpace Y] (ho : T.OnBand ord K 0) (hv : (T.wide S).JointRow (pairOrd ord) i V) :
    ∀ᶠ x in T.points 0 (T.annulus i), ∀ t ∈ S, ContDiffAt ℝ 1
      (fun u : ℂ × X => T.loose V x.1 (u.1,ord (x.1,u.1),u.2)) (x.2,t) := by
  filter_upwards [T.joint_wide hv,(ho.higher (Fin.zero_le i)).hol.filter_mono (T.annulus_zone _ _)] with x hx ho t ht
  have hu : ContDiffAt ℝ 1 (fun u : ℂ × X => ord (x.1,u.1)) (x.2,t) :=
    ContDiffAt.comp (f := Prod.fst) (x.2,t) ho.restrictScalars.contDiffAt contDiffAt_fst
  exact ContDiffAt.comp (f := fun u : ℂ × X => (u.1,ord (x.1,u.1),u.2)) _ (hx t ht)
    (contDiffAt_fst.prodMk (hu.prodMk contDiffAt_snd))

end Hilbert16.Flags.Layout.Moving
