import ColdStartV13.VisitGaussianFitNumericSupport
import ColdStartV13.VisitGaussianMeasurableSlices
import ColdStartV13.VisitGaussianPhysicalStencilCore
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
open Set Filter Finset MeasureTheory
open ColdStartV13.Quadrature ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail
open ColdStartV13.QuadratureError ColdStartV13.VisitCoefficients


open Set Filter Finset MeasureTheory
open scoped Topology
open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail ColdStartV13.Quadrature
open ColdStartV13.VisitGaussianSliceEnvelope ColdStartV13.VisitCoefficientGaussianPrimitive



open Set Finset MeasureTheory
open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail ColdStartV13.Quadrature ColdStartV13.QuadratureError
open ColdStartV13.VisitGaussianTensorRMS ColdStartV13.VisitGaussianLocalFitSchedule
namespace ColdStartV13.VisitGaussianTensorSliceBudget
noncomputable section
variable {Ω E:Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/- The exact native M²×M×M interpolant, with the true signed derivative at
its midpoint. No mixed derivative or random global certificate occurs. -/
theorem actual (μ:Measure Ω) {m k:ℕ} (hm:2≤m) (hk:4≤k)
    (F:ℝ→ℝ→ℝ→Ω→E) (Dz:ℝ→ℝ→Ω→E) {H:ℝ} (hH:0≤H):
    let b:=((m-1:ℕ):ℝ)
    let eU:=(1+valueNorm (m^2))*(2/b^(k+1))*H
    let eV:=(1+valueNorm m)*(2/b^(k+1))*H
    let eS:=(2+slopeNorm m)*(2/b^(k+1))*H
    (∀u∈unit,∀v∈unit,∀z∈unit,let D:=fun noise=>F u v z noise-interpolate (m^2) (fun t=>F t v z noise) u
      MemLp D 2 μ ∧ VisitRMS.rms μ D≤eU)→
    (∀u∈unit,∀v∈unit,∀z∈unit,let D:=fun noise=>F u v z noise-interpolate m (fun t=>F u t z noise) v
      MemLp D 2 μ ∧ VisitRMS.rms μ D≤eV)→
    (∀u∈unit,∀v∈unit,∀z∈unit,let D:=fun noise=>F u v z noise-interpolate m (fun t=>F u v t noise) z
      MemLp D 2 μ ∧ VisitRMS.rms μ D≤eV)→
    (∀u∈unit,∀v∈unit,let D:=fun noise=>Dz u v noise-interpolateSlope m (fun t=>F u v t noise) (1/2)
      MemLp D 2 μ ∧ VisitRMS.rms μ D≤eS)→
    (∀u∈unit,∀v∈unit,∀z∈unit,let V:=fun noise=>interpolateCube (m^2) m m (fun s t w=>F s t w noise) u v z-F u v z noise
      MemLp V 2 μ ∧ VisitRMS.rms μ V≤(22000/b^(k-4))*H) ∧
    ∀u∈unit,∀v∈unit,let D:=fun noise=>interpolateCubeSlopeZ (m^2) m m (fun s t w=>F s t w noise) u v (1/2)-Dz u v noise
      MemLp D 2 μ ∧ VisitRMS.rms μ D≤(22000/b^(k-4))*H:=by
  intro b eU eV eS hU hV hZ hS
  let aU:=fun u j=>mode j u
  let aV:=fun v j=>mode j v
  let aZ:=fun z j=>mode j z
  let aS:=fun j=>modeSlope j (1/2)
  have hm₀:0<m:=by omega
  have hW(u)(hu:u∈unit):Weight (m^2) (aU u)≤8*(m:ℝ)^2:=by
    simpa only [Nat.cast_pow] using value_weight (pow_pos hm₀ _) hu
  have hEW:0≤eV:=by dsimp [eV,valueNorm,b];positivity
  have hEU:0≤eU:=by dsimp [eU,valueNorm,b];positivity
  have hclock:=clocks hm hk
  have cap(u)(hu:u∈unit):eU+Weight (m^2) (aU u)*eV≤eU+(8*(m:ℝ)^2)*eV:=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (hW u hu) hEW)
  have hc(u)(hu:u∈unit):0≤eU+Weight (m^2) (aU u)*eV:=by
    exact add_nonneg hEU (mul_nonneg (nonnegWeight _ _) hEW)
  have hv(u)(hu:u∈unit)(v)(hv:v∈unit)(z)(hz:z∈unit):
      MemLp (fun noise=>F u v z noise-interpolateCube (m^2) m m (fun s t w=>F s t w noise) u v z) 2 μ ∧
      VisitRMS.rms μ (fun noise=>F u v z noise-interpolateCube (m^2) m m (fun s t w=>F s t w noise) u v z)≤(22000/b^(k-4))*H:=by
    have M:=three_axis μ (m^2) m m (aU u) (aV v) (aZ z) F u v (F u v z) eU eV eV
      (hZ u hu v hv z hz) (fun j hj=>hU u hu v hv _ (node_mem_unitInterval m j))
      (fun j hj i hi=>hV _ (node_mem_unitInterval (m^2) i) v hv _ (node_mem_unitInterval m j))
    refine ⟨M.1,M.2.trans ?_⟩
    calc eV+Weight m (aZ z)*(eU+Weight (m^2) (aU u)*eV)
      ≤eV+(8*(m:ℝ))*(eU+(8*(m:ℝ)^2)*eV):=add_le_add le_rfl (mul_le_mul (value_weight hm₀ hz) (cap u hu) (hc u hu) (by positivity))
      _≤_:=by
        have e:=mul_le_mul_of_nonneg_right hclock.1 hH
        dsimp [eU,eV,b];convert e using 1;ring
  have hs(u)(hu:u∈unit)(v)(hv:v∈unit):
      MemLp (fun noise=>Dz u v noise-interpolateCubeSlopeZ (m^2) m m (fun s t w=>F s t w noise) u v (1/2)) 2 μ ∧
      VisitRMS.rms μ (fun noise=>Dz u v noise-interpolateCubeSlopeZ (m^2) m m (fun s t w=>F s t w noise) u v (1/2))≤(22000/b^(k-4))*H:=by
    have M:=three_axis μ (m^2) m m (aU u) (aV v) aS F u v (Dz u v) eU eV eS
      (hS u hu v hv) (fun j hj=>hU u hu v hv _ (node_mem_unitInterval m j))
      (fun j hj i hi=>hV _ (node_mem_unitInterval (m^2) i) v hv _ (node_mem_unitInterval m j))
    refine ⟨M.1,M.2.trans ?_⟩
    calc eS+Weight m aS*(eU+Weight (m^2) (aU u)*eV)
      ≤eS+(16*(m:ℝ)^2)*(eU+(8*(m:ℝ)^2)*eV):=add_le_add le_rfl (mul_le_mul (slope_mid_weight hm₀) (cap u hu) (hc u hu) (by positivity))
      _≤_:=by
        have e:=mul_le_mul_of_nonneg_right hclock.2 hH
        dsimp [eU,eV,eS,b];convert e using 1;ring
  refine ⟨fun u hu v hv' z hz=>?_,fun u hu v hv=>?_⟩
  · have R:=hv u hu v hv' z hz
    have e:(fun noise=>interpolateCube (m^2) m m (fun s t w=>F s t w noise) u v z-F u v z noise)=
      (-1:ℝ) • (fun noise=>F u v z noise-interpolateCube (m^2) m m (fun s t w=>F s t w noise) u v z):=by
        funext noise
        simp only [Pi.smul_apply,neg_one_smul,neg_sub]
    dsimp only
    rw [e]
    refine ⟨R.1.const_smul _,?_⟩
    rw [VisitRMS.rms_smul,abs_neg,abs_one,one_mul]
    exact R.2
  · have R:=hs u hu v hv
    have e:(fun noise=>interpolateCubeSlopeZ (m^2) m m (fun s t w=>F s t w noise) u v (1/2)-Dz u v noise)=
      (-1:ℝ) • (fun noise=>Dz u v noise-interpolateCubeSlopeZ (m^2) m m (fun s t w=>F s t w noise) u v (1/2)):=by
        funext noise
        simp only [Pi.smul_apply,neg_one_smul,neg_sub]
    dsimp only
    rw [e]
    refine ⟨R.1.const_smul _,?_⟩
    rw [VisitRMS.rms_smul,abs_neg,abs_one,one_mul]
    exact R.2
end
end ColdStartV13.VisitGaussianTensorSliceBudget
#print axioms ColdStartV13.VisitGaussianTensorSliceBudget.actual


open ColdStartV13.QuadratureTail ColdStartV13.VisitGaussianTensorRMS
namespace ColdStartV13.VisitGaussianTwoAxisSlope
noncomputable section
variable {Ω E:Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem slope_weight {m:ℕ} (hm:0<m) {u:ℝ} (hu:u∈unit):
    Weight m (fun j=>modeSlope j u)≤16*(m:ℝ)^3:=by
  have H:=weight_bound hm (fun j=>modeSlope j u) (show 0≤2*(m:ℝ)^2 by positivity)
    (fun j hj=>(abs_modeSlope_le j hu).trans (by gcongr))
  exact H.trans_eq (by ring)

/-- A derivative can be the outer tensor factor. The other factor uses
only value errors at the outer nodes; no mixed clock/spatial jets. -/
theorem actual (μ:Measure Ω) (m:ℕ) (hm:0<m)
    (F:ℝ→ℝ→Ω→E) (J:Ω→E) (u v:ℝ) (hu:u∈unit)
    {BU BV:ℝ} (hBV:0≤BV)
    (hU:let D:=fun z=>J z-interpolateSlope (m^2) (fun t=>F t v z) u
      MemLp D 2 μ ∧ VisitRMS.rms μ D≤BU)
    (hV:∀i:ℕ,i≤m^2→let D:=fun z=>F (node (m^2) i) v z-interpolate m (fun w=>F (node (m^2) i) w z) v
      MemLp D 2 μ ∧ VisitRMS.rms μ D≤BV):
    let D:=fun z=>interpolateSlope (m^2) (fun t=>interpolate m (fun s=>F t s z) v) u-J z
    MemLp D 2 μ ∧ VisitRMS.rms μ D≤BU+16*(m:ℝ)^6*BV:=by
  intro D
  let U:=fun z=>J z-interpolateSlope (m^2) (fun t=>F t v z) u
  let V:=fun t z=>F t v z-interpolate m (fun s=>F t s z) v
  let Y:=fun z=>interpolateSlope (m^2) (fun t=>V t z) u
  have hY:=read (fun j=>modeSlope j u) V μ BV hV
  have e:D=-(U+Y):=by
    funext z
    change gridRead (m^2) (fun j=>modeSlope j u) (fun t=>interpolate m (fun s=>F t s z) v)-J z=
      -(J z-gridRead (m^2) (fun j=>modeSlope j u) (fun t=>F t v z)+
        gridRead (m^2) (fun j=>modeSlope j u) (fun t=>F t v z-interpolate m (fun s=>F t s z) v))
    rw [gridRead_sub];abel
  have hY':MemLp Y 2 μ ∧ VisitRMS.rms μ Y≤16*(m:ℝ)^6*BV:=by
    refine ⟨hY.1,hY.2.trans ?_⟩
    have h:=slope_weight (pow_pos hm 2) hu
    rw [Nat.cast_pow,←pow_mul] at h
    exact mul_le_mul_of_nonneg_right h hBV
  rw [e,←neg_one_smul ℝ (U+Y),VisitRMS.rms_smul,abs_neg,abs_one,one_mul]
  exact ⟨(hU.1.add hY'.1).const_smul _,(VisitRMS.rms_add_le μ hU.1 hY'.1).trans (add_le_add hU.2 hY'.2)⟩
end
end ColdStartV13.VisitGaussianTwoAxisSlope
#print axioms ColdStartV13.VisitGaussianTwoAxisSlope.actual


open MeasureTheory Set Finset
open ColdStartV13.GaussianSobolev
namespace ColdStartV13.VisitGaussianLiftedSlicePrice
noncomputable section
variable {ι Ω:Type*} [Fintype ι] [MeasurableSpace Ω]
local notation "E"=>V ι

theorem coordinate_rms (μ:Measure Ω) (D:Ω→E) {C J:ℝ} (hC:0≤C) (_hJ:0≤J)
    (hD:∀i:ι,MemLp (fun z=>D z i) 2 μ ∧ (∫z,(D z i)^2 ∂μ)≤C^2*J):
    MemLp D 2 μ ∧ VisitRMS.rms μ D≤C*Real.sqrt ((Fintype.card ι:ℝ)*J):=by
  have hLp:MemLp D 2 μ:=MemLp.of_eval_piLp (fun i=>(hD i).1)
  refine ⟨hLp,?_⟩
  have hi(i:ι):Integrable (fun z=>(D z i)^2) μ:=(hD i).1.integrable_sq
  have h:(∫z,‖D z‖^2 ∂μ)≤(Fintype.card ι:ℝ)*(C^2*J):=by
    simp only [EuclideanSpace.real_norm_sq_eq]
    rw [integral_finsetSum univ (fun i _=>hi i)]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _=>(hD i).2)
  have hR:VisitRMS.rms μ D=Real.sqrt (∫z,‖D z‖^2 ∂μ):=by
    have hh:=hLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    have hpos:0≤∫z,‖D z‖^2 ∂μ:=integral_nonneg (fun _=>sq_nonneg _)
    rw [VisitRMS.rms,hh]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,ENNReal.toReal_ofReal (Real.rpow_nonneg hpos _),Real.sqrt_eq_rpow,one_div]
  rw [hR]
  apply (Real.sqrt_le_sqrt h).trans_eq
  rw [show (Fintype.card ι:ℝ)*(C^2*J)=C^2*((Fintype.card ι:ℝ)*J) by ring,
    Real.sqrt_mul (sq_nonneg C),Real.sqrt_sq hC]

end
end ColdStartV13.VisitGaussianLiftedSlicePrice
#print axioms ColdStartV13.VisitGaussianLiftedSlicePrice.coordinate_rms


open ColdStartV13.VisitGaussianTensorSliceBudget ColdStartV13.VisitGaussianLiftedSlicePrice
open ColdStartV13.VisitGaussianTwoAxisSlope ColdStartV13.VisitGaussianLocalNumeric
namespace ColdStartV13.VisitGaussianFullSliceBudget
noncomputable section
variable {ι Ω:Type*} [Fintype ι] [MeasurableSpace Ω]
local notation "E"=>V ι

theorem project_grid (p:ℕ) (w:ℕ→ℝ) (F:ℝ→E) (i:ι):
    gridRead p w F i=gridRead p w (fun x=>F x i):=by
  let π:E→L[ℝ]ℝ:=PiLp.proj (𝕜:=ℝ) 2 (fun _:ι=>ℝ) i
  change π (gridRead p w F)=_
  simp only [gridRead_eq,map_sum,map_smul]
  rfl

theorem value (μ:Measure Ω) {m k:ℕ} (hm:2≤m) (hk:6≤k)
    (F:ℝ→ℝ→ℝ→Ω→E) (Dz Dt:ℝ→ℝ→Ω→E) {J:ℝ} (hJ:0≤J):
    let b:=((m-1:ℕ):ℝ)
    let Cu:=(1+valueNorm (m^2))*(2/b^(k+1))
    let Cv:=(1+valueNorm m)*(2/b^(k+1))
    let Cz:=(2+slopeNorm m)*(2/b^(k+1))
    let Ct:=(2+slopeNorm (m^2))*(2/b^(k+1))
    (∀i:ι,∀u∈unit,∀v∈unit,∀c∈unit,let D:=fun z=>F u v c z i-interpolate (m^2) (fun t=>F t v c z i) u
      MemLp D 2 μ ∧ (∫z,(D z)^2 ∂μ)≤Cu^2*J) →
    (∀i:ι,∀u∈unit,∀v∈unit,∀c∈unit,let D:=fun z=>F u v c z i-interpolate m (fun t=>F u t c z i) v
      MemLp D 2 μ ∧ (∫z,(D z)^2 ∂μ)≤Cv^2*J) →
    (∀i:ι,∀u∈unit,∀v∈unit,∀c∈unit,let D:=fun z=>F u v c z i-interpolate m (fun t=>F u v t z i) c
      MemLp D 2 μ ∧ (∫z,(D z)^2 ∂μ)≤Cv^2*J) →
    (∀i:ι,∀u∈unit,∀v∈unit,let D:=fun z=>Dz u v z i-interpolateSlope m (fun t=>F u v t z i) (1/2)
      MemLp D 2 μ ∧ (∫z,(D z)^2 ∂μ)≤Cz^2*J) →
    (∀i:ι,∀u∈unit,∀v∈unit,let D:=fun z=>Dt u v z i-interpolateSlope (m^2) (fun t=>F t v (1/2) z i) u
      MemLp D 2 μ ∧ (∫z,(D z)^2 ∂μ)≤Ct^2*J) →
    let C:=(22000/b^(k-6))*Real.sqrt ((Fintype.card ι:ℝ)*J)
    (∀u∈unit,∀v∈unit,∀c∈unit,let D:=fun z=>interpolateCube (m^2) m m (fun t x y=>F t x y z) u v c-F u v c z
      MemLp D 2 μ ∧ VisitRMS.rms μ D≤C) ∧
    (∀u∈unit,∀v∈unit,let D:=fun z=>interpolateCubeSlopeZ (m^2) m m (fun t x y=>F t x y z) u v (1/2)-Dz u v z
      MemLp D 2 μ ∧ VisitRMS.rms μ D≤C) ∧
    (∀u∈unit,∀v∈unit,let D:=fun z=>interpolateSlope (m^2) (fun t=>interpolate m (fun x=>F t x (1/2) z) v) u-Dt u v z
      MemLp D 2 μ ∧ VisitRMS.rms μ D≤C):=by
  intro b Cu Cv Cz Ct hU hV hZ hS ht C
  let H:=Real.sqrt ((Fintype.card ι:ℝ)*J)
  have hb:1≤b:=by dsimp [b];exact_mod_cast (show 1≤m-1 by omega)
  have hC: (22000/b^(k-4))*H≤C:=by
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hb (by omega))
  have hCu:0≤Cu:=by dsimp [Cu,valueNorm];positivity
  have hCv:0≤Cv:=by dsimp [Cv,valueNorm];positivity
  have hCz:0≤Cz:=by dsimp [Cz,slopeNorm];positivity
  have hCt:0≤Ct:=by dsimp [Ct,slopeNorm];positivity
  let UU:=fun u v c z=>F u v c z-interpolate (m^2) (fun t=>F t v c z) u
  let VV:=fun u v c z=>F u v c z-interpolate m (fun t=>F u t c z) v
  let ZZ:=fun u v c z=>F u v c z-interpolate m (fun t=>F u v t z) c
  let SS:=fun u v z=>Dz u v z-interpolateSlope m (fun t=>F u v t z) (1/2)
  let TT:=fun u v z=>Dt u v z-interpolateSlope (m^2) (fun t=>F t v (1/2) z) u
  have U(u)(hu:u∈unit)(v)(hv:v∈unit)(c)(hc:c∈unit):
      MemLp (UU u v c) 2 μ ∧ VisitRMS.rms μ (UU u v c)≤Cu*H:=
    coordinate_rms μ _ hCu hJ (fun i=>by simpa only [UU,PiLp.sub_apply,QuadratureTensor.interpolate,project_grid] using hU i u hu v hv c hc)
  have V(u)(hu:u∈unit)(v)(hv:v∈unit)(c)(hc:c∈unit):
      MemLp (VV u v c) 2 μ ∧ VisitRMS.rms μ (VV u v c)≤Cv*H:=
    coordinate_rms μ _ hCv hJ (fun i=>by simpa only [VV,PiLp.sub_apply,QuadratureTensor.interpolate,project_grid] using hV i u hu v hv c hc)
  have Z(u)(hu:u∈unit)(v)(hv:v∈unit)(c)(hc:c∈unit):
      MemLp (ZZ u v c) 2 μ ∧ VisitRMS.rms μ (ZZ u v c)≤Cv*H:=
    coordinate_rms μ _ hCv hJ (fun i=>by simpa only [ZZ,PiLp.sub_apply,QuadratureTensor.interpolate,project_grid] using hZ i u hu v hv c hc)
  have S(u)(hu:u∈unit)(v)(hv:v∈unit):
      MemLp (SS u v) 2 μ ∧ VisitRMS.rms μ (SS u v)≤Cz*H:=
    coordinate_rms μ _ hCz hJ (fun i=>by simpa only [SS,PiLp.sub_apply,interpolateSlope,project_grid] using hS i u hu v hv)
  have TT'(u)(hu:u∈unit)(v)(hv:v∈unit):
      MemLp (TT u v) 2 μ ∧ VisitRMS.rms μ (TT u v)≤Ct*H:=
    coordinate_rms μ _ hCt hJ (fun i=>by simpa only [TT,PiLp.sub_apply,interpolateSlope,project_grid] using ht i u hu v hv)
  obtain ⟨h1,h2⟩:=VisitGaussianTensorSliceBudget.actual μ hm (by omega:4≤k) F Dz (Real.sqrt_nonneg _) U V Z S
  refine ⟨fun u hu v hv c hc=>⟨(h1 u hu v hv c hc).1,(h1 u hu v hv c hc).2.trans hC⟩,
    fun u hu v hv=>⟨(h2 u hu v hv).1,(h2 u hu v hv).2.trans hC⟩,fun u hu v hv=>?_⟩
  have hmid:(1/2:ℝ)∈unit:=by norm_num [unit]
  have h:=VisitGaussianTwoAxisSlope.actual μ m (by omega) (fun u v=>F u v (1/2)) (Dt u v) u v hu
    (mul_nonneg hCv (Real.sqrt_nonneg _)) (TT' u hu v hv) (fun j _=>V _ (node_mem_unitInterval _ _) v hv _ hmid)
  refine ⟨h.1,h.2.trans ?_⟩
  have e: Ct*H+16*(m:ℝ)^6*(Cv*H)=(Ct+16*(m:ℝ)^6*Cv)*H:=by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (u_slope_cap hm hk) (Real.sqrt_nonneg _)
end
end ColdStartV13.VisitGaussianFullSliceBudget
#print axioms ColdStartV13.VisitGaussianFullSliceBudget.value

