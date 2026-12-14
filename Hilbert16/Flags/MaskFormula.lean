module

public import Hilbert16.Flags.MaskRoot
public import Hilbert16.Flags.MaskPin

@[expose] public section

/-! A fixed holomorphic germ with all finite-order growth
and cutoff estimates. The exponent may depend on the order.
The formulas for implicit sections and derivatives do not. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit

variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}

open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}

open Reexpansion (compose)
variable [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ E]

namespace Masks
variable {M : Masks l}

structure Formula (M : Masks l) (x : ι → X) (f q : ι → X → Y) : Prop where
  pair : ∀ n,M.Pair n x f q
  hol : ∀ᶠ i in l,AnalyticAt ℂ (q i) (x i)
  agree : read q x =ᶠ[l] read f x

omit [NormedSpace ℂ X] [NormedSpace ℂ Y] in
theorem Pair.lower {m : ℕ} (h : M.Pair n x f q) (hm : m ≤ n) : M.Pair m x f q := by
  obtain ⟨a,ha,h⟩ := h
  have lower {v : ℝ} {r : ι × ℝ → X → Y} (ht : Orders M.test M.U v n (x ∘ Prod.fst) r) :
      Orders M.test M.U v m (x ∘ Prod.fst) r :=
    ⟨ht.smooth.mono fun _ hv => hv.of_le (by exact_mod_cast hm),fun k hk => ht.bound k (hk.trans hm)⟩
  exact ⟨a,ha,lower h.live,lower h.frozen,lower h.gap⟩

namespace Formula

theorem pure (hg : ∀ n,ExpJets l M.V n f x) (ha : ∀ᶠ i in l,AnalyticAt ℂ (f i) (x i)) :
    M.Formula x f f := ⟨fun n => .refl (hg n),ha,.rfl⟩

theorem comp {r : ι → Y → E} (hg : M.Formula (read f x) g r) (hf : M.Formula x f q) :
    M.Formula x (compose g f) (compose r q) := by
  refine ⟨fun n => (hg.pair n).comp (hf.pair n) hf.agree,?_,?_⟩
  · filter_upwards [hg.hol,hf.hol,hf.agree] with i hg hf he
    exact hg.comp_of_eq hf he
  filter_upwards [hf.agree,hg.agree] with i hf hg
  exact (congrArg (r i) hf).trans hg

theorem prod {b c : ι → X → E} (h : M.Formula x f q) (ht : M.Formula x b c) :
    M.Formula x (fun i y => (f i y,b i y)) (fun i y => (q i y,c i y)) :=
  ⟨fun n => (h.pair n).prod (ht.pair n),(h.hol.and ht.hol).mono fun _ h => h.1.prod h.2,
    (h.agree.and ht.agree).mono fun _ h => Prod.ext h.1 h.2⟩

theorem congr {b c : ι → X → Y} (h : M.Formula x f q) (hb : Agrees l x f b) (hc : Agrees l x q c) :
    M.Formula x b c := by
  refine ⟨fun n => (h.pair n).cong hb hc,(h.hol.and hc).mono fun _ h => h.1.congr h.2,?_⟩
  filter_upwards [h.agree,hb,hc] with i ha hb hc
  exact (hc.eq_of_nhds.symm.trans ha).trans hb.eq_of_nhds

variable [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]

theorem dir (h : M.Formula x f q) (w : X) :
    M.Formula x (partialValue w ∘ f) (fun i => pin (x i) (partialValue w (f i)) (partialValue w (q i))) :=
  ⟨fun n => ((h.pair (n+1)).partial w).pin,h.hol.mono fun _ ha => (partial_hol ha w).add analyticAt_const,
    .of_forall fun _ => pin_here ..⟩

theorem implicit [CompleteSpace X] {K L : ι → X × Y → Y}
    (hK : M.Formula (read (Reexpansion.graph f) x) K L)
    (hz : ∀ᶠ i in l,ContinuousAt (f i) (x i) ∧ ∀ᶠ z in 𝓝 (x i),K i (z,f i z) = 0)
    (hu : ∀ᶠ i in l,IsUnit (ds (K i) (x i,f i (x i))))
    (he : ExpBound l M.V (fun i => Ring.inverse (ds (K i) (x i,f i (x i)))))
    (hv : ExpBound l M.V (read f x)) : M.Formula x f (roots L x f) := by
  have hh : ∀ᶠ i in l,AnalyticAt ℂ (L i) (x i,f i (x i)) ∧ L i (x i,f i (x i)) = 0 := by
    filter_upwards [hK.hol,hK.agree,hz] with i ha he hz
    exact ⟨ha,he.trans hz.2.self_of_nhds⟩
  exact ⟨fun n => ((hK.pair (n+1)).implicit hh hz hu he hv).lower (Nat.le_succ n),
    .of_forall fun _ => chosen_hol ..,.of_forall fun _ => chosen_here ..⟩

end Formula
end Masks


end Hilbert16.Flags.Response
