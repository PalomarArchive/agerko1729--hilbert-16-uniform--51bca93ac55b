module

public import Hilbert16.Flags.Intrinsic.Protocol

@[expose] public section

/-! Signed representations which retain the uniform threshold and
all ambient freezing estimates of the input models. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ)

structure Jetted (J : Set Y) (U : Tree n Y (n+1)) : Prop where
  signed : L.Development bg J U
  frozen : ∃ k M,L.FreezingSinceTree k M bg J U le_rfl

variable {L bg} {J K : Set Y} {U V : Tree n Y (n+1)}
lemma JetResolved.jetted (h : L.JetResolved bg J U) : L.Jetted bg J U := ⟨h.signed,h.frozen⟩

lemma Jetted.restrict (h : L.Jetted bg J U) (hk : K ⊆ J) : L.Jetted bg K U :=
  ⟨h.signed.restrict hk,by obtain ⟨k,M,h⟩ := h.frozen;exact ⟨k,M,h.restrict hk⟩⟩

lemma Jetted.atom [IsScalarTower ℝ ℂ Y] (e : Exponent (n+1)) {g : Y → ℂ} (hg : AnalyticOnNhd ℂ g J) :
    L.Jetted bg J (Tree.atom le_rfl e g) :=
  ⟨Development.atom _ hg,0,1,(FreezingOnTree.atom one_pos _ _ hg).since 0⟩

lemma Jetted.common (h : L.Jetted bg J U) (g : L.Jetted bg J V) :
    ∃ k M,L.FreezingSinceTree k M bg J U le_rfl ∧ L.FreezingSinceTree k M bg J V le_rfl := by
  obtain ⟨k,M,h⟩ := h.frozen
  obtain ⟨d,A,g⟩ := g.frozen
  exact ⟨max k d,max M A,(h.later (le_max_left ..)).larger (le_max_left ..),
    (g.later (le_max_right ..)).larger (le_max_right ..)⟩

lemma Jetted.plus (h : L.Jetted bg J U) (g : L.Jetted bg J V) : L.Jetted bg J (U.plus V) := by
  obtain ⟨k,M,hu,hv⟩ := h.common g
  exact ⟨h.signed.plus g.signed,k,M,hu.plus hv⟩

lemma Jetted.product (h : L.Jetted bg J U) (g : L.Jetted bg J V) : L.Jetted bg J (U.product V) := by
  obtain ⟨k,M,hu,hv⟩ := h.common g
  exact ⟨h.signed.product g.signed,k,M,hu.product hv⟩

end Hilbert16.Flags.Layout

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer Complexify
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
  (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ)
  {F H : B.X × B.Y → ℂ} {f : B.Scalar}

def JetPresented (F : B.X × B.Y → ℂ) := ∃ (U : Tree D.n (ComplexSpace B.Y) (D.n+1)) (J : Set (ComplexSpace B.Y)),
  J ∈ 𝓝 (incline B.Y B.b) ∧ D.M.Jetted bg J U ∧ U.root ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] F

lemma jetPresented_atom (e : Exponent (D.n+1)) {a : ComplexSpace B.Y → ℂ} (ha : AnalyticAt ℂ a (incline B.Y B.b))
    (he : ∀ᶠ w in B.nearby, a (incline B.Y w.2) = F w) :
    G.JetPresented bg ((Complex.ofReal ∘ G.W.monomial e) * F) := by
  have hu : AnalyticOnNhd ℂ a {y | AnalyticAt ℂ a y} := fun _ h => h
  refine ⟨Tree.atom le_rfl e a,_,ha.eventually_analyticAt,Jetted.atom _ hu,?_⟩
  filter_upwards [he] with w he
  rw [comp_apply,Tree.atom_root,Tree.atomFn,point_character]
  exact congrArg (_ * ·) he

lemma jetPresented_const (c : ℂ) : G.JetPresented bg (fun _ => c) := by
  have hh := G.jetPresented_atom bg 0 (a:=fun _ => c) (F:=fun _ => c) analyticAt_const
    (Eventually.of_forall fun _ => rfl)
  simpa [Scales.one,Pi.mul_def] using hh

lemma jetPresented_monomial (e : Exponent (D.n+1)) : G.JetPresented bg (Complex.ofReal ∘ G.W.monomial e) := by
  have hh := G.jetPresented_atom bg e (a:=fun _ => 1) (F:=1) analyticAt_const (Eventually.of_forall fun _ => rfl)
  rwa [mul_one] at hh

variable {G bg}
namespace JetPresented

lemma presented (hf : G.JetPresented bg (Complex.ofReal ∘ f)) : f ∈ (G.presented bg).ring := by
  obtain ⟨U,J,hj,hu,hf⟩ := hf
  exact ⟨U,J,hj,hu.signed,hf⟩

lemma congr (hf : G.JetPresented bg F) (he : F =ᶠ[B.nearby] H) : G.JetPresented bg H := by
  obtain ⟨U,J,hj,hd,hf⟩ := hf
  exact ⟨U,J,hj,hd,hf.trans he⟩

lemma add (hf : G.JetPresented bg F) (hg : G.JetPresented bg H) : G.JetPresented bg (F+H) := by
  obtain ⟨U,J,hj,hd,hf⟩ := hf
  obtain ⟨V,K,hk,he,hg⟩ := hg
  refine ⟨U.plus V,J∩K,inter_mem hj hk,(hd.restrict inter_subset_left).plus (he.restrict inter_subset_right),?_⟩
  rw [Tree.plus_root]
  exact hf.add hg

lemma mul (hf : G.JetPresented bg F) (hg : G.JetPresented bg H) : G.JetPresented bg (F*H) := by
  obtain ⟨U,J,hj,hd,hf⟩ := hf
  obtain ⟨V,K,hk,he,hg⟩ := hg
  refine ⟨U.product V,J∩K,inter_mem hj hk,(hd.restrict inter_subset_left).product (he.restrict inter_subset_right),?_⟩
  rw [Tree.product_root]
  exact hf.mul hg

end JetPresented

def jetPresented (G : StateGraph D B) (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ) : B.GermRing where
  ring :=
    { carrier := {f | G.JetPresented bg (Complex.ofReal ∘ f)}
      zero_mem' := G.jetPresented_const _ 0
      one_mem' := G.jetPresented_const _ 1
      neg_mem' := fun hf => ((G.jetPresented_const bg (-1)).mul hf).congr (Eventually.of_forall fun _ => by simp)
      add_mem' := fun hf hg => (JetPresented.add hf hg).congr (Eventually.of_forall fun _ => (Complex.ofReal_add ..).symm)
      mul_mem' := fun hf hg => (JetPresented.mul hf hg).congr (Eventually.of_forall fun _ => (Complex.ofReal_mul ..).symm) }
  germ := fun hf he => JetPresented.congr hf (he.fun_comp Complex.ofReal)
  constants := fun c => G.jetPresented_const _ c

end Hilbert16.Insertion.StateGraph
