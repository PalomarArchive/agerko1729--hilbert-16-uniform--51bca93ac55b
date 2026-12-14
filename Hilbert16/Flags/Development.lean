module

public import Hilbert16.Flags.ActiveJoint

@[expose] public section

/-! A signed presentation with a holomorphic root and common
admissible tests for the entire tree. Trimming preserves such
a presentation whenever all strictly earlier coefficients vanish. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {k d : ℕ} {D E : Tree n Y (n+1)}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}

structure Moving.Developed (T : L.Moving m A B U p) (ord : β × ℂ → Y) (D : Tree n Y (n+1)) : Prop where
  fits : T.NearFits ord D le_rfl
  joint : T.ActiveJointRows ord D le_rfl
  hol : ∀ᶠ x in T.points 0 (T.zone (Fin.last n)), AnalyticAt ℂ D.root (T.point ord x)

def Develops (L : Layout f l n) (k : ℕ) (A : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y)
    (D : Tree n Y (n+1)) : Prop :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → (T.delay k).Developed ord D

structure Development (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (D : Tree n Y (n+1)) : Prop where
  legal : D.Legal J
  side : L.SideTree bg J D le_rfl
  tests : ∃ k, ∀ᶠ A in atTop, L.Develops k A bg J D

lemma Moving.Developed.delay (h : T.Developed ord D) (k : ℕ) : (T.delay k).Developed ord D :=
  ⟨h.fits.delay k,h.joint.delay k,h.hol.filter_mono (T.delay_le _ _ _)⟩

lemma Develops.later (h : L.Develops k A bg J D) (hk : k ≤ d) : L.Develops d A bg J D := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hk
  intro β m _ B U p T ord K hi
  rw [← T.delay_delay]
  exact (h T hi).delay _

lemma Develops.near (h : L.Develops k A bg J D) : L.NearAll k A bg J D le_rfl :=
  fun T _ _ hi => (h T hi).fits

lemma Family.development (hd : L.Family bg J D) (hs : L.SideTree bg J D le_rfl) : L.Development bg J D := by
  refine ⟨hd.tree.legal,hs,0,?_⟩
  filter_upwards [hd.tree.fits,hd.joint,hd.outer] with A hf hj ho β m _ B U p T ord K hi
  rw [Moving.delay_zero]
  exact ⟨(hf T hi).near,(hj T hi).active,ho T hi⟩

namespace Development
lemma tree (hd : L.Development bg J D) : L.NearTree bg J D le_rfl := by
  obtain ⟨k,hk⟩ := hd.tests
  exact ⟨hd.legal,k,hk.mono fun _ h => h.near⟩

lemma restrict (hd : L.Development bg J D) (hk : K ⊆ J) : L.Development bg K D := by
  obtain ⟨k,ha⟩ := hd.tests
  refine ⟨hd.legal.restrict hk,hd.side.mono hk,k,?_⟩
  filter_upwards [ha] with A ha β m _ B U p T ord W hi
  exact ha T (hi.mono hk)

theorem trim (hd : L.Development bg J D) (hv : D.Cleared J 0) : L.Development bg J D.trim := by
  obtain ⟨k,ha⟩ := hd.tests
  refine ⟨hd.legal.trim,hd.side.trim hd.tree hv,k+D.trimCost,?_⟩
  filter_upwards [ha] with A ha β m _ B U p T ord K hi
  have he := ha.later (Nat.le_add_right k D.trimCost) T hi
  exact ⟨he.fits.trim (NearAll.discards ha.near hd.legal hv T hi),he.joint.trim,he.hol⟩

theorem atom [IsScalarTower ℝ ℂ Y] (e : Exponent (n+1)) {g : Y → ℂ} (hg : AnalyticOnNhd ℂ g J) :
    L.Development bg J (Tree.atom le_rfl e g) := by
  have hd := certified_atom (L := L) (bg := bg) le_rfl e hg
  refine ⟨hd.legal,SideTree.atom _ _ _ _ _ hg.continuousOn,0,?_⟩
  filter_upwards [hd.fits] with A hf β m _ B U p T ord K hi
  rw [Moving.delay_zero]
  refine ⟨(hf T hi).near,(T.joint_atom _ _ hi.band (hg.mono hi.subset)).active,?_⟩
  filter_upwards [(hi.band.higher (Fin.zero_le (Fin.last n))).mem] with x hx
  exact analytic_atom _ _ (hg _ (hi.subset hx))

theorem product (hd : L.Development bg J D) (he : L.Development bg J E) : L.Development bg J (D.product E) := by
  obtain ⟨k,hk⟩ := hd.tests
  obtain ⟨d,hv⟩ := he.tests
  refine ⟨hd.legal.product he.legal,hd.side.product he.side hd.legal he.legal,max k d,?_⟩
  filter_upwards [hk,hv] with A ha hb β m _ B U p T ord K hi
  have h₁ := ha.later (le_max_left k d) T hi
  have h₂ := hb.later (le_max_right k d) T hi
  refine ⟨h₁.fits.product h₂.fits hd.legal he.legal,(T.delay _).active_joint_product h₁.joint h₂.joint,?_⟩
  rw [Tree.product_root]
  exact (h₁.hol.and h₂.hol).mono fun _ h => h.1.mul h.2

theorem plus (hd : L.Development bg J D) (he : L.Development bg J E) : L.Development bg J (D.plus E) := by
  obtain ⟨k,hk⟩ := hd.tests
  obtain ⟨d,hv⟩ := he.tests
  refine ⟨(hd.tree.plus he.tree).legal,hd.side.plus he.side hd.legal he.legal,max k d,?_⟩
  filter_upwards [hk,hv] with A ha hb β m _ B U p T ord K hi
  have h₁ := ha.later (le_max_left k d) T hi
  have h₂ := hb.later (le_max_right k d) T hi
  refine ⟨h₁.fits.plus h₂.fits hd.legal he.legal,?_,?_⟩
  · unfold Tree.plus
    exact (T.delay _).active_joint_sum _ (by intro i _; cases i <;> first | exact h₁.joint | exact h₂.joint)
  rw [Tree.plus_root]
  exact (h₁.hol.and h₂.hol).mono fun _ h => h.1.add h.2

end Development
end Hilbert16.Flags.Layout


