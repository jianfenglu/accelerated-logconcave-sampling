import ColdStartV13.VisitCanonicalObservedSideBundle

/-! Continuity in the genuinely retained array of the finite side
normalizer and its heat numerator. A Gaussian scalar in the parameter
is factored out before dominated integration, so the argument is global. -/
namespace ColdStartV13.VisitGainTimeContinuousSideMass
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitSideGaussianReference ColdStartV13.VisitCanonicalSideConvolution
open ColdStartV13.VisitActualNativeSideHaarConditional ColdStartV13.VisitCanonicalSideRowMass
open ColdStartV13.VisitNativeFibreMass ColdStartV13.VisitCanonicalFibreScale
open ColdStartV13.VisitSideReferenceExact (atom_norm_sq)
open ColdStartV13.VisitRetainedGaussianSplit ColdStartV13.VisitNativeTraceRead
open ColdStartV13.HeatEquation (weight)
noncomputable section
variable {d n : ℕ}

theorem bound (j : Fin n) (a : ArraySpace n d) (z : Space d×Space d) :
    ‖z.1‖^2+‖z.2‖^2≤3*‖rejoin j (a,z)‖^2+2*‖a‖^2 := by
  let y := rejoin j (a,z)
  have hp : y.1=z.1 := by
    change z.1+0=z.1
    exact add_zero _
  have h₁ : ‖z.1‖≤‖y‖ := hp ▸ norm_fst_le y
  have he : y.2-a=(atom j z.2).2 := by
    change a+(atom j z.2).2-a=_
    abel
  have hn : ‖(atom j z.2).2‖=‖z.2‖ := by
    nlinarith [atom_norm_sq j z.2,norm_nonneg (atom j z.2).2,norm_nonneg z.2]
  have h₂ : ‖z.2‖≤‖y‖+‖a‖ := by
    have hy := norm_sub_le y.2 a
    rw [he,hn] at hy
    exact hy.trans (add_le_add (norm_snd_le y) le_rfl)
  have h₁' := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  have h₂' := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  change ‖z.1‖^2+‖z.2‖^2≤3*‖y‖^2+2*‖a‖^2
  nlinarith [sq_nonneg (‖y‖-‖a‖)]

theorem scaled (j : Fin n) (f : State d n→ℝ)
    {C b : ℝ} (hC : 0≤C) (hb : 0≤b) (hf : ∀y,f y≤C*Real.exp (-b*‖y‖^2))
    (a : ArraySpace n d) (z : Space d×Space d) :
    Real.exp (-(b/2)*‖a‖^2)*f (rejoin j (a,z))≤
      C*(Real.exp (-(b/4)*‖z.1‖^2)*Real.exp (-(b/4)*‖z.2‖^2)) := by
  refine (mul_le_mul_of_nonneg_left (hf _) (Real.exp_nonneg _)).trans ?_
  rw [mul_comm (Real.exp (-(b/2)*‖a‖^2)),mul_assoc,←Real.exp_add,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
  nlinarith [mul_le_mul_of_nonneg_left (bound j a z) hb,
    mul_nonneg hb (sq_nonneg ‖rejoin j (a,z)‖)]

private theorem continuous_integral {E F : Type*} [TopologicalSpace E] [FirstCountableTopology E] [TopologicalSpace F]
    [MeasurableSpace F] [BorelSpace F] (μ : Measure F) (K : E×F→ℝ) (hK : Continuous K)
    (bound : F→ℝ) (hBound : Integrable bound μ) (h : ∀x y,‖K (x,y)‖≤bound y) :
    Continuous (fun x : E=>∫y,K (x,y) ∂μ) := by
  have hM (x : E) : AEStronglyMeasurable (fun y : F=>K (x,y)) μ :=
    (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hD (x : E) : ∀ᵐ y ∂μ,‖K (x,y)‖≤bound y := ae_of_all _ (h x)
  have hC (y : F) : Continuous (fun x : E=>K (x,y)) :=
    hK.comp (continuous_id.prodMk continuous_const)
  exact MeasureTheory.continuous_of_dominated hM hD hBound (ae_of_all _ hC)

theorem mass (j : Fin n) (f : State d n→ℝ)
    (hF : Continuous f) (hP : ∀y,0<f y) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (hf : ∀y,f y≤C*Real.exp (-b*‖y‖^2)) :
    Continuous (fun a=>sideTotal j a f) := by
  let V := (volume : Measure (Space d))
  let D := fun w : Space d=>Real.exp (-(b/4)*‖w‖^2)
  let K := fun a : ArraySpace n d=>Real.exp (-(b/2)*‖a‖^2)
  have hD : Integrable D V := gauss_integrable (by positivity)
  have hI : Integrable (fun z : Space d×Space d=>C*(D z.1*D z.2)) (sideHaar d) :=
    (hD.mul_prod hD).const_mul C
  have hR : Continuous (fun z : ArraySpace n d×(Space d×Space d)=>rejoin j z) :=
    (filled_cont j).comp ((continuous_snd.fst.prodMk continuous_fst).prodMk continuous_snd.snd)
  have hK : Continuous K := by unfold K; fun_prop
  have hAll : Continuous (fun z : ArraySpace n d×(Space d×Space d)=>K z.1*f (rejoin j z)) :=
    (hK.comp continuous_fst).mul (hF.comp hR)
  have hT : Continuous (fun a : ArraySpace n d=>∫ z, K a*f (rejoin j (a,z)) ∂sideHaar d) := by
    refine continuous_integral (sideHaar d)
      (fun q : ArraySpace n d×(Space d×Space d)=>K q.1*f (rejoin j q))
      hAll (fun z=>C*(D z.1*D z.2)) hI ?_
    intro a z
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hP _).le)]
    exact scaled j f hC.le hb.le hf a z
  have he : (fun a : ArraySpace n d=>∫ z,K a*f (rejoin j (a,z)) ∂sideHaar d)=
      fun a=>K a*sideTotal j a f := by
    funext a
    rw [integral_const_mul]
    congr 1
    exact integral_prod _ (fibre_pair_integrable j a f hF hP hC hb hf)
  rw [he] at hT
  have h := hT.div hK (fun a=>(Real.exp_pos _).ne')
  change Continuous (fun a : ArraySpace n d=>K a*sideTotal j a f/K a) at h
  have hfun : (fun a : ArraySpace n d=>K a*sideTotal j a f/K a)=fun a=>sideTotal j a f := by
    funext a
    exact mul_div_cancel_left₀ _ (Real.exp_pos _).ne'
  rwa [hfun] at h

theorem heat (j : Fin n) (f : State d n→ℝ) (z : Space d×Space d)
    (hF : Continuous f) (hP : ∀y,0<f y) {C b β r : ℝ} (hC : 0<C) (hb : 0<b) (hr : 0<r)
    (hf : ∀y,f y≤C*Real.exp (-b*‖y‖^2)) :
    Continuous (fun a=>heatSide j a f β r z) := by
  let V := (volume : Measure (Space d))
  let D := fun w : Space d=>Real.exp (-(b/4)*‖w‖^2)
  let K := fun a : ArraySpace n d=>Real.exp (-(b/2)*‖a‖^2)
  let W := fun w : Space d=>weight r z.2 (β • w)
  let L := fun w : Space d=>C*D z.1*D w
  have hI : Integrable L V := (gauss_integrable (d:=d) (b:=b/4) (by positivity)).const_mul _
  have hR : Continuous (fun q : ArraySpace n d×Space d=>rejoin j (q.1,(z.1,q.2))) :=
    (filled_cont j).comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have hK : Continuous K := by unfold K; fun_prop
  have hW : Continuous W := by unfold W weight; fun_prop
  have hAll : Continuous (fun q : ArraySpace n d×Space d=>K q.1*(f (rejoin j (q.1,(z.1,q.2)))*W q.2)) :=
    (hK.comp continuous_fst).mul ((hF.comp hR).mul (hW.comp continuous_snd))
  have hT : Continuous (fun a : ArraySpace n d=>∫ w, K a*(f (rejoin j (a,(z.1,w)))*W w) ∂V) := by
    refine continuous_integral V
      (fun q : ArraySpace n d×Space d=>K q.1*(f (rejoin j (q.1,(z.1,q.2)))*W q.2))
      hAll L hI ?_
    intro a w
    have hw0 : 0≤W w := Real.exp_nonneg _
    have hw1 : W w≤1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (hP _).le hw0))]
    calc
      _ ≤ K a*f (rejoin j (a,(z.1,w))) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hP _).le hw1) (Real.exp_nonneg _)
      _ ≤ L w := by
        rw [show L w=C*(D z.1*D w) by unfold L; ring]
        exact scaled j f hC.le hb.le hf a (z.1,w)
  have he : (fun a : ArraySpace n d=>∫ w, K a*(f (rejoin j (a,(z.1,w)))*W w) ∂V)=
      fun a=>K a*heatSide j a f β r z := by
    funext a
    rw [integral_const_mul]
    rfl
  rw [he] at hT
  have h := hT.div hK (fun a=>(Real.exp_pos _).ne')
  change Continuous (fun a : ArraySpace n d=>K a*heatSide j a f β r z/K a) at h
  have hfun : (fun a : ArraySpace n d=>K a*heatSide j a f β r z/K a)=fun a=>heatSide j a f β r z := by
    funext a
    exact mul_div_cancel_left₀ _ (Real.exp_pos _).ne'
  rwa [hfun] at h

#print axioms scaled
#print axioms mass
#print axioms heat
end
end ColdStartV13.VisitGainTimeContinuousSideMass
