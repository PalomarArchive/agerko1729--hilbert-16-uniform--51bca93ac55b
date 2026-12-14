module

public import Hilbert16.Interior.Encoded

@[expose] public section

/-! # Products, projections and homogeneous tests -/

noncomputable section
open Set
namespace Hilbert16.Projection.Encoded

variable {α E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {s : α → Set E}

theorem prod {u : α → Set F} (h : Encoded s) (g : Encoded u) : Encoded (fun a => s a ×ˢ u a) := by
  obtain ⟨t,ht,hp,he⟩ := h
  obtain ⟨w,hw,hq,hf⟩ := g
  let M : (ℝ × E) × (ℝ × F) → ℝ × (E × F) := fun z => (z.1.1*z.2.1,z.2.1 • z.1.2,z.1.1 • z.2.2)
  have ha (z) : AnalyticAt ℝ M z :=
    ((analyticAt_fst.comp analyticAt_fst).mul (analyticAt_fst.comp analyticAt_snd)).prod
    (((analyticAt_fst.comp analyticAt_snd).smul (analyticAt_snd.comp analyticAt_fst)).prod
      ((analyticAt_fst.comp analyticAt_fst).smul (analyticAt_snd.comp analyticAt_snd)))
  refine ⟨_,(ht.prod hw).map M ha,?_,?_⟩
  · rintro _ _ ⟨z,⟨h,h'⟩,rfl⟩; exact mul_pos (hp _ _ h) (hq _ _ h')
  rintro a ⟨x,y⟩
  constructor
  · rintro ⟨h,g⟩
    obtain ⟨d,hd⟩ := (he a x).mp h
    obtain ⟨r,hr⟩ := (hf a y).mp g
    exact ⟨d*r,((d,d • x),(r,r • y)),⟨hd,hr⟩,by simp [M,smul_smul,mul_comm]⟩
  rintro ⟨l,⟨⟨d,v⟩,⟨r,z⟩⟩,⟨h,g⟩,heq⟩
  have hl : d*r = l := congrArg Prod.fst heq
  have hv : r • v = l • x := congrArg (fun u => u.2.1) heq
  have hz : d • z = l • y := congrArg (fun u => u.2.2) heq
  rw [← hl,mul_comm,mul_smul] at hv
  rw [← hl,mul_smul] at hz
  have h₁ := smul_right_injective E (hq _ _ g).ne' hv
  have h₂ := smul_right_injective F (hp _ _ h).ne' hz
  exact ⟨(he _ _).mpr ⟨d,h₁ ▸ h⟩,(hf _ _).mpr ⟨r,h₂ ▸ g⟩⟩

theorem image (h : Encoded s) (f : E → F) (g : ℝ × E → F) (n : ℕ) (hg : ∀ z, AnalyticAt ℝ g z)
    (hh : ∀ r : ℝ, 0 < r → ∀ x, g (r,r • x) = r^n • f x) :
    Encoded (fun a => f '' s a) := by
  obtain ⟨t,ht,hp,he⟩ := h
  let M : ℝ × E → ℝ × F := fun z => (z.1^n,g z)
  refine ⟨_,ht.map M (fun z => (analyticAt_fst.pow n).prod (hg z)),?_,?_⟩
  · rintro _ _ ⟨z,hz,rfl⟩; exact pow_pos (hp _ _ hz) _
  intro a y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨d,hd⟩ := (he a x).mp hx
    exact ⟨d^n,(d,d • x),hd,Prod.ext rfl (hh _ (hp a _ hd) x)⟩
  rintro ⟨l,⟨d,v⟩,hd,heq⟩
  have hpos : 0 < d := hp _ _ hd
  let x := d⁻¹ • v
  have hv : d • x = v := smul_inv_smul₀ hpos.ne' _
  have hl : d^n = l := congrArg Prod.fst heq
  have hy : g (d,v) = l • y := congrArg Prod.snd heq
  rw [← hv,hh _ hpos,← hl] at hy
  exact ⟨x,(he _ _).mpr ⟨d,by rw [hv]; exact hd⟩,smul_right_injective F (pow_ne_zero _ hpos.ne') hy⟩

theorem map (h : Encoded s) (f : E → F) (hf : ∀ z, AnalyticAt ℝ f z)
    (hs : ∀ (r : ℝ) x, f (r • x) = r • f x) : Encoded (fun a => f '' s a) :=
  h.image f (fun z => f z.2) 1 (fun _ => (hf _).comp analyticAt_snd)
    (fun r _ x => by simpa using hs r x)

theorem test (h : Encoded s) (p : E → Prop) (q : ℝ × E → Prop)
    (hg : ∀ {t : α → Set (ℝ × E)}, Presented t → Presented (fun a => {y ∈ t a | q y}))
    (hh : ∀ r : ℝ, 0 < r → ∀ x, q (r,r • x) ↔ p x) :
    Encoded (fun a => {x ∈ s a | p x}) := by
  obtain ⟨t,ht,hp,he⟩ := h
  refine ⟨_,hg ht,fun _ _ h => hp _ _ h.1,fun a x => ?_⟩
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨r,hr⟩ := (he _ _).mp hx
    exact ⟨r,hr,(hh _ (hp _ _ hr) _).mpr hy⟩
  rintro ⟨r,hx,hy⟩
  exact ⟨(he _ _).mpr ⟨r,hx⟩,(hh _ (hp _ _ hx) _).mp hy⟩

theorem equation [FiniteDimensional ℝ F] (h : Encoded s) (f : E → F) (hf : ∀ z, AnalyticAt ℝ f z)
    (he : ∀ (r : ℝ) x, f (r • x) = r • f x) : Encoded (fun a => {x ∈ s a | f x = 0}) :=
  h.test _ (fun z => f z.2 = 0) (fun h => h.equation _ (fun _ => (hf _).comp analyticAt_snd))
    (fun _ hr x => by simp [he,hr.ne'])

theorem positive (h : Encoded s) (f : E → ℝ) (hf : ∀ z, AnalyticAt ℝ f z)
    (he : ∀ (r : ℝ) x, f (r • x) = r * f x) : Encoded (fun a => {x ∈ s a | 0 < f x}) :=
  h.test _ (fun z => 0 < f z.2) (fun h => h.positive _ (fun _ => (hf _).comp analyticAt_snd))
    (fun _ hr x => by simp [he,hr])

theorem inter [FiniteDimensional ℝ E] {u : α → Set E} (h : Encoded s) (g : Encoded u) :
    Encoded (fun a => s a ∩ u a) := by
  have he : (fun a => s a ∩ u a) =
      fun a => Prod.fst '' {z ∈ s a ×ˢ u a | z.1-z.2 = 0} := by
    ext a x
    constructor
    · exact fun h => ⟨(x,x),⟨h,sub_self _⟩,rfl⟩
    rintro ⟨z,⟨⟨h,h'⟩,he⟩,rfl⟩
    exact ⟨h,(sub_eq_zero.mp he).symm ▸ h'⟩
  rw [he]
  exact ((h.prod g).equation _ (fun _ => analyticAt_fst.sub analyticAt_snd)
    (fun _ _ => (smul_sub ..).symm)).map _ (fun _ => analyticAt_fst) (fun _ _ => rfl)

end Hilbert16.Projection.Encoded

