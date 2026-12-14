module

public import Hilbert16.Interior.Known

@[expose] public section

/-! # Arithmetic and tests on compactly encoded graphs -/

noncomputable section
open Set
namespace Hilbert16.Projection.Known

variable {α E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {s : α → Set E} {f g : α → E → F} {k : α → E → F × V} {u v : α → E → ℝ}

theorem fst (h : Known s k) : Known s (fun a x => (k a x).1) :=
  h.linear _ (fun _ => analyticAt_fst) (fun _ _ => rfl)

theorem snd (h : Known s k) : Known s (fun a x => (k a x).2) :=
  h.linear _ (fun _ => analyticAt_snd) (fun _ _ => rfl)

theorem const [FiniteDimensional ℝ F] (hs : Encoded s) (c : F) : Known s (fun _ _ => c) :=
  parameter hs (fun _ => c)

theorem equation [FiniteDimensional ℝ F] (h : Known s f) : Encoded (fun a => {x ∈ s a | f a x = 0}) := by
  have he := (Encoded.equation h Prod.snd (fun _ => analyticAt_snd) (fun _ _ => rfl)).map
    Prod.fst (fun _ => analyticAt_fst) (fun _ _ => rfl)
  convert he using 1
  ext a x
  constructor
  · exact fun h => ⟨(x,f a x),⟨⟨h.1,rfl⟩,h.2⟩,rfl⟩
  rintro ⟨z,⟨⟨hx,he⟩,hv⟩,rfl⟩
  exact ⟨hx,he.symm.trans hv⟩

theorem positive (h : Known s u) : Encoded (fun a => {x ∈ s a | 0 < u a x}) := by
  have he := (Encoded.positive h Prod.snd (fun _ => analyticAt_snd) (fun _ _ => rfl)).map
    Prod.fst (fun _ => analyticAt_fst) (fun _ _ => rfl)
  convert he using 1
  ext a x
  constructor
  · exact fun h => ⟨(x,u a x),⟨⟨h.1,rfl⟩,h.2⟩,rfl⟩
  rintro ⟨z,⟨⟨hx,he⟩,hv⟩,rfl⟩
  exact ⟨hx,he ▸ hv⟩

theorem neg (h : Known s f) : Known s (fun a x => -f a x) :=
  h.linear _ (fun _ => analyticAt_id.neg) (fun _ _ => (smul_neg ..).symm)

variable [FiniteDimensional ℝ E]

theorem add (h : Known s f) (k : Known s g) : Known s (fun a x => f a x+g a x) :=
  (h.pair k).linear _ (fun _ => analyticAt_fst.add analyticAt_snd) (fun _ _ => (smul_add ..).symm)

theorem sub (h : Known s f) (k : Known s g) : Known s (fun a x => f a x-g a x) :=
  (h.pair k).linear _ (fun _ => analyticAt_fst.sub analyticAt_snd) (fun _ _ => (smul_sub ..).symm)

theorem smul (h : Known s u) (k : Known s f) : Known s (fun a x => u a x • f a x) := by
  refine (h.pair k).hom (fun w => w.1 • w.2) 1 (fun _ => analyticAt_fst.smul analyticAt_snd) ?_
  intro r x
  simp [smul_smul,pow_two,mul_right_comm]

theorem mul (h : Known s u) (k : Known s v) : Known s (fun a x => u a x*v a x) := h.smul k

theorem cmul {f g : α → E → ℂ} (h : Known s f) (k : Known s g) : Known s (fun a x => f a x*g a x) := by
  refine (h.pair k).hom (fun w => w.1*w.2) 1 (fun _ => analyticAt_fst.mul analyticAt_snd) ?_
  intro r x
  change (r • x.1)*(r • x.2) = r^2 • (x.1*x.2)
  simp only [Complex.real_smul,Complex.ofReal_pow]
  ring

theorem pow (h : Known s u) (n : ℕ) : Known s (fun a x => u a x^n) := by
  induction n with
  | zero => simpa using const h.domain (1:ℝ)
  | succ n ih => simpa [pow_succ] using ih.mul h

theorem sum [FiniteDimensional ℝ F] {ι : Type} {f : ι → α → E → F}
    (hs : Encoded s) (h : ∀ i, Known s (f i)) (S : Finset ι) : Known s (fun a x => ∑ i ∈ S, f i a x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const hs (0:F)
  | insert i S hi ih => simpa [hi] using (h i).add ih

theorem pi [FiniteDimensional ℝ F] {ι : Type} [Fintype ι] {f : α → E → ι → F}
    (hs : Encoded s) (h : ∀ i, Known s (fun a x => f a x i)) : Known s f := by
  classical
  let lift := fun (i : ι) (v : F) (j : ι) => if j = i then v else 0
  have hv (i) : Known s (fun a x => lift i (f a x i)) := by
    refine (h i).linear (lift i) (fun _ => AnalyticAt.pi fun j => ?_) ?_
    · split
      · exact analyticAt_id
      exact analyticAt_const
    intro r v
    ext j
    simp [lift,smul_ite]
  refine (sum hs hv Finset.univ).congr fun a x _ => ?_
  ext j
  simp [lift,Finset.sum_apply]

end Hilbert16.Projection.Known
