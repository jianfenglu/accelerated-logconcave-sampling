import ColdStartV13.VisitStackScaledLagConsumer
import ColdStartV13.VisitStackProgramLinearRoutes

namespace ColdStartV13.VisitStackObservedLagSum
open Set MeasureTheory ContinuousLinearMap Finset
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackProgramLinearRoutes ColdStartV13.VisitStackRoutedSmall
open ColdStartV13.VisitStackScaledObservedRead ColdStartV13.VisitStackScaledReadRows
open ColdStartV13.VisitStackScaledReadIdentity ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackLagIntegrated ColdStartV13.VisitStackLagEnergy
open scoped BigOperators ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ}
local notation "A" => Array E n
local notation "S" => E×A

/-- Raw input versus observed output is significant: this is the center and
actual Θ after the chart, not the center and A before the local chart. -/
def outRead (P : Program E n) : S→L[ℝ]Reads E n :=
  (Lx P).comp (ContinuousLinearMap.fst ℝ E A) +
    ((La P)+(Lb P)).comp (ContinuousLinearMap.snd ℝ E A)

theorem outRead_eq (P : Program E n) (z : S) :
    outRead P z=readInputs P z.1 z.2 z.2 := by
  rw [routed_exact]
  simp [outRead,add_assoc]

theorem actual_out_scaled (R : Radii n) (P : Program E n) (x : E) (b : A) :
    outRead (scaled R P) (x,forward R b)=scaleReads R (outRead P (x,b)) := by
  rw [outRead_eq,outRead_eq]
  exact scaled_reads R P x b b

theorem outRead_price (P : Program E n) (h : weightsOk P) :
    ‖outRead P‖≤2*(2+2*(n:ℝ)) := by
  have h₁ := (generic_position_route_norm P h).1
  have h₂ := (routes_norm P h).2
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  calc
    _ ≤ ‖Lx P z.1‖+‖(La P+Lb P) z.2‖ := norm_add_le _ _
    _ ≤ (2+2*(n:ℝ))*‖z‖+(2+2*(n:ℝ))*‖z‖ :=
      add_le_add
        (((Lx P).le_opNorm _).trans (mul_le_mul h₁ (norm_fst_le _) (norm_nonneg _) (by positivity)))
        (((La P+Lb P).le_opNorm _).trans (mul_le_mul h₂ (norm_snd_le _) (norm_nonneg _) (by positivity)))
    _ = _ := by ring

/-- Insert only the native coordinate of a block. Extra center
slots are real readout slots, but are not coordinates of A. -/
def part : {n : ℕ} → ReadIdx n → (E×Array E n) → (E×Array E n)
  | 0,false,z => (z.1,0)
  | 0,true,z => (0,z.2)
  | _+1,.inl i,z => let w := part i (z.1,z.2.1); (w.1,(w.2,0))
  | _+1,.inr none,_ => 0
  | _+1,.inr (some false),z => (0,(0,(z.2.2.1,0)))
  | _+1,.inr (some true),z => (0,(0,(0,z.2.2.2)))

theorem part_sum (z : S) : (∑ i : ReadIdx n,part i z)=z := by
  induction n with
  | zero =>
    change (∑ i : Bool,part (n:=0) i z)=z
    rw [Fintype.sum_bool]
    exact Prod.ext (by simp [part]) (by simp [part])
  | succ n ih =>
    let I := ((ContinuousLinearMap.fst ℝ E (Array E n)).prod
      ((ContinuousLinearMap.inl ℝ (Array E n) (E×E)).comp
        (ContinuousLinearMap.snd ℝ E (Array E n))))
    change (∑ i : ReadIdx n ⊕ Option Bool,part (n:=n+1) i z)=z
    rw [Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_bool]
    have he : (∑ i : ReadIdx n,part (n:=n+1) (.inl i) z)=I (z.1,z.2.1) := by
      change (∑ i : ReadIdx n,I (part i (z.1,z.2.1)))=I (z.1,z.2.1)
      rw [←map_sum,ih]
    rw [he]
    apply Prod.ext
    · change z.1+(0+(0+0))=z.1
      simp
    · apply Prod.ext
      · change z.2.1+(0+(0+0))=z.2.1
        simp
      · apply Prod.ext
        · change (0:E)+(0+(0+z.2.2.1))=z.2.2.1
          simp
        · change (0:E)+(0+(z.2.2.2+0))=z.2.2.2
          simp

/-- Keep one scalar log defect per physical observation; its
covector has two or three coordinate marks, which are not themselves
assumed to be gradients. -/
def stage : {n : ℕ} → ReadIdx n → Fin (n+1)
  | 0,_ => 0
  | _+1,.inl i => (stage i).castSucc
  | n+1,.inr _ => Fin.last (n+1)

def rel (p r : S→ℝ) (z : S) : ℝ := Real.log (p z)-Real.log (r z)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- The chart factor cancels exactly against the true product of
conditional reference corrections. No likelihood normalizer enters
the derivative; no probabilistic independence is introduced. -/
theorem reference_product (e : S≃S) (f ref g comp jac : S→ℝ)
    (j : Fin (n+1)→S→ℝ)
    (hf : ∀y,0<f y) (hr : ∀y,0<ref y) (hc : ∀y,0<comp y) (hJ : ∀y,0<jac y)
    (hg : ∀y,g y=jac y*f (e.symm y))
    (ht : ∀y,jac y*ref (e.symm y)=comp y*(∏i,Real.exp (j i y))) :
    (fun y=>rel g comp y-rel f ref (e.symm y))=fun y=>∑i,j i y := by
  funext y
  have h := congrArg Real.log (ht y)
  rw [Real.log_mul (hJ y).ne' (hr _).ne',
    Real.log_mul (hc y).ne' (Finset.prod_ne_zero_iff.mpr (fun i _=>(Real.exp_pos _).ne')),
    Real.log_prod (fun i _=>(Real.exp_pos (j i y)).ne')] at h
  simp only [Real.log_exp] at h
  unfold rel
  rw [hg y,Real.log_mul (hJ y).ne' (hf _).ne']
  linarith

/-- Sum the literal rowwise lag equations in the observed coordinates.
The array-score coboundaries cancel without replacing the shared raw
score by zero. This outputs Dℓobs−Dℓraw on the fixed observed tape. -/
theorem telescope (P : Program E n) (e : S≃S) (y : S) (raw obs : S→ℝ)
    (j : Fin (n+1)→S→ℝ) (m : ReadIdx n→E)
    (hi : DifferentiableAt ℝ e.symm y) (h₀ : DifferentiableAt ℝ raw (e.symm y))
    (h₁ : DifferentiableAt ℝ obs y) (hj : ∀i,DifferentiableAt ℝ (j i) y)
    (hLog : (fun z=>obs z-raw (e.symm z))=fun z=>∑i,j i z)
    (hRow : ∀b u, fderiv ℝ (j b) y u =
      ∑i ∈ univ with stage i = b,
        (inner ℝ (m i) (takeRead i (outRead P u)) +
          fderiv ℝ raw (e.symm y) (part i (u-fderiv ℝ e.symm y u)))) :
    ∀ u, fderiv ℝ obs y u-fderiv ℝ raw (e.symm y) u =
      ∑i,inner ℝ (m i) (takeRead i (outRead P u)) := by
  intro u
  let D := fderiv ℝ raw (e.symm y)
  let v := fderiv ℝ e.symm y u
  have he : fderiv ℝ obs y u-D v=∑i,fderiv ℝ (j i) y u := by
    have h := congrArg (fun F : S→ℝ=>fderiv ℝ F y u) hLog
    change fderiv ℝ (obs-raw ∘ e.symm) y u=fderiv ℝ (fun z=>∑i,j i z) y u at h
    rw [fderiv_sub h₁ (h₀.comp y hi),fderiv_comp y h₀ hi,fderiv_fun_sum (fun i _=>hj i)] at h
    simpa only [_root_.sub_apply,ContinuousLinearMap.comp_apply,
      _root_.sum_apply,D,v] using h
  rw [Finset.sum_congr rfl (fun b _=>hRow b u),
    Finset.sum_fiberwise Finset.univ (stage (n:=n)),sum_add_distrib] at he
  change fderiv ℝ obs y u-D v=(∑i,inner ℝ (m i) (takeRead i (outRead P u)))+
    ∑i,D (part i (u-v)) at he
  rw [←map_sum,part_sum,map_sub] at he
  linarith

/-- Correct output-side version of the stack contraction. The radius
scaling is in P and μ may be the original joint Ω disintegration. -/
theorem integrated_output {Ω X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [CompleteSpace E]
    (P : Program E n) (h : weightsOk P) (μ : Measure Ω) (J : X→L[ℝ]S) (hJ : ‖J‖≤1)
    (m : Ω→ReadIdx n→E) (g : Ω→X)
    (hCov : ∀ᵐ w ∂μ, ∀u,inner ℝ (g w) u=∑i,inner ℝ (m w i) (takeRead i (outRead P (J u))))
    (hg : AEStronglyMeasurable (fun w=>‖g w‖^2) μ)
    (hm : ∀i,Integrable (fun w=>‖m w i‖^2) μ) :
    (∫ w,‖g w‖^2 ∂μ)≤(3*(n:ℝ)+2)*(2*(2+2*(n:ℝ)))^2*∑i,∫ w,‖m w i‖^2 ∂μ := by
  let D := (outRead P).comp J
  let C := fun (_ : Ω) i=>(takeRead i).comp D
  have hD : ‖D‖≤2*(2+2*(n:ℝ)) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (outRead_price P h) hJ (norm_nonneg J) (by positivity)).trans_eq (mul_one _))
  have hC : ∀ᵐ w ∂μ, (∑i,‖(1:ℝ) • C w i‖^2)≤(3*(n:ℝ)+2)*(2*(2+2*(n:ℝ)))^2 :=
    Filter.Eventually.of_forall fun w=>by simp only [one_smul]; exact coordinate_price D hD
  simpa only [inv_one,one_smul] using integrated_lag μ (fun (_:ReadIdx n)=>(1:ℝ))
    (fun _=>by norm_num) C m g hCov hC hg (fun i=>by simpa only [inv_one,one_smul] using hm i)
end
end ColdStartV13.VisitStackObservedLagSum
#print axioms ColdStartV13.VisitStackObservedLagSum.outRead_eq
#print axioms ColdStartV13.VisitStackObservedLagSum.actual_out_scaled
#print axioms ColdStartV13.VisitStackObservedLagSum.outRead_price
#print axioms ColdStartV13.VisitStackObservedLagSum.part_sum
#print axioms ColdStartV13.VisitStackObservedLagSum.reference_product
#print axioms ColdStartV13.VisitStackObservedLagSum.telescope
#print axioms ColdStartV13.VisitStackObservedLagSum.integrated_output
