module

public import Hilbert16.Interior.Encoding

@[expose] public section

/-! # Calculus of functions with encoded graphs -/

noncomputable section
open Set
namespace Hilbert16.Projection

variable {α E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

def Known (s : α → Set E) (f : α → E → F) := Encoded (fun a => {z : E × F | z.1 ∈ s a ∧ z.2 = f a z.1})

namespace Known

variable {s t : α → Set E} {f g : α → E → F} {v : α → E → V}

theorem domain (h : Known s f) : Encoded s := by
  have he : s = fun a => Prod.fst '' {z : E × F | z.1 ∈ s a ∧ z.2 = f a z.1} := by
    ext a x
    exact ⟨fun h => ⟨(x,f a x),⟨h,rfl⟩,rfl⟩,fun ⟨_,h,he⟩ => he ▸ h.1⟩
  rw [he]
  exact Encoded.map h _ (fun _ => analyticAt_fst) (fun _ _ => rfl)

theorem congr (h : Known s f) (he : ∀ a x, x ∈ s a → f a x = g a x) : Known s g := by
  unfold Known at *
  convert h using 1
  ext a z
  exact and_congr_right fun h => by rw [he _ _ h]

theorem restrict [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (h : Known s f)
    (ht : Encoded t) (he : ∀ a, t a ⊆ s a) : Known t f := by
  have hh := Encoded.inter h (ht.prod (Encoded.univ (E := F)))
  unfold Known
  convert hh using 1
  ext a z
  exact ⟨fun h => ⟨⟨he _ h.1,h.2⟩,h.1,mem_univ _⟩,fun h => ⟨h.2.1,h.1.2⟩⟩

theorem ident (hs : Encoded s) : Known s (fun _ x => x) := by
  have h := hs.map (fun x => (x,x)) (fun _ => analyticAt_id.prod analyticAt_id) (fun _ _ => rfl)
  unfold Known
  convert h using 1
  ext a z
  exact ⟨fun h => ⟨z.1,h.1,Prod.ext rfl h.2.symm⟩,fun ⟨x,h,he⟩ => he ▸ ⟨h,rfl⟩⟩

theorem parameter [FiniteDimensional ℝ F] (hs : Encoded s) (p : α → F) : Known s (fun a _ => p a) :=
  hs.prod (Encoded.parameter p)

theorem pair [FiniteDimensional ℝ E] (h : Known s f) (g : Known s v) : Known s (fun a x => (f a x,v a x)) := by
  let M := fun z : (E × F) × (E × V) => z.1.1-z.2.1
  let G := fun z : (E × F) × (E × V) => (z.1.1,z.1.2,z.2.2)
  have hM (z) : AnalyticAt ℝ M z := (analyticAt_fst.comp analyticAt_fst).sub (analyticAt_fst.comp analyticAt_snd)
  have hG (z) : AnalyticAt ℝ G z := (analyticAt_fst.comp analyticAt_fst).prod
    ((analyticAt_snd.comp analyticAt_fst).prod (analyticAt_snd.comp analyticAt_snd))
  have ht := ((Encoded.prod h g).equation M hM (fun _ _ => (smul_sub ..).symm)).map G hG (fun _ _ => rfl)
  unfold Known
  convert ht using 1
  ext a z
  constructor
  · rintro ⟨hx,he⟩
    exact ⟨((z.1,f a z.1),(z.1,v a z.1)),⟨⟨⟨hx,rfl⟩,hx,rfl⟩,sub_self _⟩,Prod.ext rfl he.symm⟩
  rintro ⟨⟨⟨x,w⟩,⟨y,t⟩⟩,⟨⟨⟨hx,hw⟩,hy,ht⟩,he⟩,rfl⟩
  change w = f a x at hw
  change t = v a y at ht
  subst w t
  have he : x = y := sub_eq_zero.mp he
  subst y
  exact ⟨hx,rfl⟩

theorem compose [FiniteDimensional ℝ F] {t : α → Set F} {v : α → F → V}
    (h : Known s f) (g : Known t v) (ht : ∀ a x, x ∈ s a → f a x ∈ t a) :
    Known s (fun a x => v a (f a x)) := by
  let M := fun z : (E × F) × (F × V) => z.1.2-z.2.1
  let G := fun z : (E × F) × (F × V) => (z.1.1,z.2.2)
  have hM (z) : AnalyticAt ℝ M z := (analyticAt_snd.comp analyticAt_fst).sub (analyticAt_fst.comp analyticAt_snd)
  have hG (z) : AnalyticAt ℝ G z := (analyticAt_fst.comp analyticAt_fst).prod (analyticAt_snd.comp analyticAt_snd)
  have hh := ((Encoded.prod h g).equation M hM (fun _ _ => (smul_sub ..).symm)).map G hG (fun _ _ => rfl)
  unfold Known
  convert hh using 1
  ext a z
  constructor
  · rintro ⟨hx,he⟩
    exact ⟨((z.1,f a z.1),(f a z.1,z.2)),⟨⟨⟨hx,rfl⟩,ht _ _ hx,he⟩,sub_self _⟩,rfl⟩
  rintro ⟨⟨⟨x,w⟩,⟨y,t⟩⟩,⟨⟨⟨hx,hw⟩,hy,ht⟩,he⟩,rfl⟩
  change w = f a x at hw
  change t = v a y at ht
  subst w t
  exact ⟨hx,congrArg (v a) (sub_eq_zero.mp he).symm⟩

theorem hom (h : Known s f) (g : F → V) (n : ℕ) (hg : ∀ z, AnalyticAt ℝ g z)
    (hn : ∀ (r : ℝ) y, g (r • y) = r^(n+1) • g y) : Known s (fun a x => g (f a x)) := by
  let M := fun z : E × F => (z.1,g z.2)
  let G := fun z : ℝ × E × F => (z.1^n • z.2.1,g z.2.2)
  have hG (z) : AnalyticAt ℝ G z :=
    ((analyticAt_fst.pow n).smul (analyticAt_fst.comp analyticAt_snd)).prod ((hg _).comp (analyticAt_snd.comp analyticAt_snd))
  have he (r : ℝ) (_ : 0 < r) (z) : G (r,r • z) = r^(n+1) • M z :=
    Prod.ext (by simp [M,G,pow_succ,mul_smul]) (hn _ _)
  have hh := Encoded.image h M G _ hG he
  unfold Known
  convert hh using 1
  ext a z
  constructor
  · exact fun h => ⟨(z.1,f a z.1),⟨h.1,rfl⟩,Prod.ext rfl h.2.symm⟩
  rintro ⟨y,⟨hy,he⟩,rfl⟩
  exact ⟨hy,congrArg g he⟩

theorem linear (h : Known s f) (g : F → V) (hg : ∀ z, AnalyticAt ℝ g z)
    (hn : ∀ (r : ℝ) y, g (r • y) = r • g y) : Known s (fun a x => g (f a x)) :=
  h.hom g 0 hg (by simpa using hn)

theorem clm (h : Known s f) (g : F →L[ℝ] V) : Known s (fun a x => g (f a x)) :=
  h.linear g g.analyticAt g.map_smul

end Known
end Hilbert16.Projection
