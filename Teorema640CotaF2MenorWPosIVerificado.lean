import Teorema640CotaF2MenorWPosI
import Mathlib.Tactic.Ring

namespace CuadradosMagicos3x3.Nivel3

/-!
# Verificación estructural del Teorema #640 de MILO (`cota_F2_menor_W_posI_mm_c1`)

Módulo Lake autocontenido que importa el extracto puro `Teorema640CotaF2MenorWPosI`
y certifica cuatro motores estructurales independientes junto con el Teorema Maestro:
1. `motor1_cotas_refinadas_cuatro_cuadrantes_640`: desglose exacto por `(s2, sgn q)`
   con mejoras `5 * F^2 < W` (`s2 = 1, q ≤ 0`) y `7 * F^2 < 3 * W` (`s2 = -1, q > 0`).
2. `motor2_salto_discreto_mod8_y_paridad_F_640`: equivalencia `F^2 % 8 = 1 ↔ F % 2 = 1`
   y mejora discreta `F^2 + 8 ≤ W` con `8 ∣ (W - F^2)`.
3. `motor3_optimalidad_familias_infinitas_640`: familias infinitas exactas para todo
   impar `F ≥ 3` con `W = F^2 + 16` en ambas ramas `s2 = 1` (`T = F^2 - 8, q = 3`) y
   `s2 = -1` (`T = F^2 + 8, q = -1`), probando la optimalidad asintótica `W / F^2 → 1`.
4. `motor4_necesidad_hipotesis_contraejemplos_640`: contraejemplos enteros explícitos
   que demuestran la necesidad estricta de `T % 8 = 1`, `W % 8 = 1` y `T < W`.
-/

/-- **Motor 1**: Desglose refinado en los cuatro cuadrantes `(s2, sgn q)`, mejorando
    `F^2 < W` a `5 * F^2 < W` cuando `s2 = 1, q ≤ 0` y a `7 * F^2 < 3 * W` cuando `s2 = -1, q > 0`. -/
theorem motor1_cotas_refinadas_cuatro_cuadrantes_640
    (F W T s2 q : ℤ)
    (hF : 0 < F)
    (hTlow : -W < T) (hThigh : T < W)
    (hFmod : F ^ 2 % 8 = 1) (hWmod : W % 8 = 1) (hTmod : T % 8 = 1)
    (hs2 : s2 = 1 ∨ s2 = -1)
    (hq : W + 2 * s2 * T = F ^ 2 * q) :
    (s2 = 1 ∧ 0 < q ∧ 3 ≤ q ∧ F ^ 2 < W) ∨
    (s2 = 1 ∧ q ≤ -5 ∧ 5 * F ^ 2 < W) ∨
    (s2 = -1 ∧ 7 ≤ q ∧ 7 * F ^ 2 < 3 * W) ∨
    (s2 = -1 ∧ q ≤ -1 ∧ F ^ 2 < W) := by
  have hF2_pos : 0 < F ^ 2 := by positivity
  rcases hs2 with rfl | rfl
  · have hmod : (W + 2 * 1 * T) % 8 = 3 := by omega
    have hqmod : q % 8 = 3 := by
      have h1 : (F ^ 2 * q) % 8 = (F ^ 2 % 8 * (q % 8)) % 8 := Int.mul_emod (F ^ 2) q 8
      rw [← hq, hmod, hFmod] at h1
      omega
    by_cases hqpos : 0 < q
    · have hq3 : 3 ≤ q := by omega
      have h3F2 : 3 * F ^ 2 ≤ F ^ 2 * q := by
        have := mul_le_mul_of_nonneg_left hq3 (le_of_lt hF2_pos)
        linarith only [this]
      exact Or.inl ⟨rfl, hqpos, hq3, by linarith only [h3F2, hq, hThigh]⟩
    · have hqneg : q ≤ -5 := by omega
      have hle : F ^ 2 * q ≤ -5 * F ^ 2 := by
        have := mul_le_mul_of_nonneg_left hqneg (le_of_lt hF2_pos)
        linarith only [this]
      exact Or.inr (Or.inl ⟨rfl, hqneg, by linarith only [hle, hq, hTlow]⟩)
  · have hmod : (W + 2 * (-1) * T) % 8 = 7 := by omega
    have hqmod : q % 8 = 7 := by
      have h1 : (F ^ 2 * q) % 8 = (F ^ 2 % 8 * (q % 8)) % 8 := Int.mul_emod (F ^ 2) q 8
      rw [← hq, hmod, hFmod] at h1
      omega
    by_cases hqpos : 0 < q
    · have hq7 : 7 ≤ q := by omega
      have h7F2 : 7 * F ^ 2 ≤ F ^ 2 * q := by
        have := mul_le_mul_of_nonneg_left hq7 (le_of_lt hF2_pos)
        linarith only [this]
      exact Or.inr (Or.inr (Or.inl ⟨rfl, hq7, by linarith only [h7F2, hq, hTlow]⟩))
    · have hqneg : q ≤ -1 := by omega
      have hle : F ^ 2 * q ≤ -F ^ 2 := by
        have := mul_le_mul_of_nonneg_left hqneg (le_of_lt hF2_pos)
        linarith only [this]
      exact Or.inr (Or.inr (Or.inr ⟨rfl, hqneg, by linarith only [hle, hq, hThigh]⟩))

/-- **Motor 2**: Equivalencia `F^2 % 8 = 1 ↔ F % 2 = 1` y salto discreto `F^2 + 8 ≤ W`
    con `8 ∣ (W - F^2)` bajo las hipótesis del Teorema `#640`. -/
theorem motor2_salto_discreto_mod8_y_paridad_F_640 :
    (∀ F : ℤ, F ^ 2 % 8 = 1 ↔ F % 2 = 1) ∧
    (∀ F W T s2 : ℤ,
      0 < F → -W < T → T < W →
      F ^ 2 % 8 = 1 → W % 8 = 1 → T % 8 = 1 →
      (s2 = 1 ∨ s2 = -1) → F ^ 2 ∣ W + 2 * s2 * T →
      F ^ 2 + 8 ≤ W ∧ (8 : ℤ) ∣ W - F ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro F
    have hsq : F ^ 2 % 8 = ((F % 8) * (F % 8)) % 8 := by
      rw [pow_two, Int.mul_emod]
    have hcases : F % 8 = 0 ∨ F % 8 = 1 ∨ F % 8 = 2 ∨ F % 8 = 3 ∨
                  F % 8 = 4 ∨ F % 8 = 5 ∨ F % 8 = 6 ∨ F % 8 = 7 := by omega
    rcases hcases with h | h | h | h | h | h | h | h <;> rw [h] at hsq <;> omega
  · intro F W T s2 hF hTlow hThigh hFmod hWmod hTmod hs2 hdiv
    have hlt := cota_F2_menor_W_posI_mm_c1 F W T s2 hF hTlow hThigh hFmod hWmod hTmod hs2 hdiv
    refine ⟨by omega, ?_⟩
    exact ⟨(W - F ^ 2) / 8, by omega⟩

/-- **Motor 3**: Optimalidad asintótica de `F^2 < W` en ambas ramas `s2 = 1` y `s2 = -1`:
    para todo entero impar `F ≥ 3`, existe una solución con `W = F^2 + 16`. -/
theorem motor3_optimalidad_familias_infinitas_640 :
    ∀ F : ℤ, 3 ≤ F → F % 2 = 1 →
      -- Rama s2 = 1: W = F^2 + 16, T = F^2 - 8, W + 2*T = 3*F^2
      (let W := F ^ 2 + 16
       let T := F ^ 2 - 8
       0 < F ∧ -W < T ∧ T < W ∧
       F ^ 2 % 8 = 1 ∧ W % 8 = 1 ∧ T % 8 = 1 ∧
       F ^ 2 ∣ W + 2 * 1 * T) ∧
      -- Rama s2 = -1: W = F^2 + 16, T = F^2 + 8, W - 2*T = -F^2
      (let W := F ^ 2 + 16
       let T := F ^ 2 + 8
       0 < F ∧ -W < T ∧ T < W ∧
       F ^ 2 % 8 = 1 ∧ W % 8 = 1 ∧ T % 8 = 1 ∧
       F ^ 2 ∣ W + 2 * (-1) * T) := by
  intro F hF3 hFodd
  have hF2mod : F ^ 2 % 8 = 1 := (motor2_salto_discreto_mod8_y_paridad_F_640.1 F).mpr hFodd
  have hF2_ge9 : 9 ≤ F ^ 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · refine ⟨by omega, by linarith, by linarith, hF2mod, by omega, by omega, ⟨3, by ring⟩⟩
  · refine ⟨by omega, by linarith, by linarith, hF2mod, by omega, by omega, ⟨-1, by ring⟩⟩

/-- **Motor 4**: Necesidad estricta de las hipótesis del Teorema `#640` mediante
    contraejemplos enteros explícitos donde `F^2 ≥ W`. -/
theorem motor4_necesidad_hipotesis_contraejemplos_640 :
    -- (1) Omitiendo T % 8 = 1 (F = 3, W = 9, T = 0, s2 = 1): F^2 = W
    (∃ F W T s2 : ℤ,
      0 < F ∧ -W < T ∧ T < W ∧
      F ^ 2 % 8 = 1 ∧ W % 8 = 1 ∧ T % 8 ≠ 1 ∧
      (s2 = 1 ∨ s2 = -1) ∧ F ^ 2 ∣ W + 2 * s2 * T ∧ ¬ (F ^ 2 < W)) ∧
    -- (2) Omitiendo W % 8 = 1 y T % 8 = 1 (F = 3, W = 5, T = 2, s2 = 1): F^2 > W
    (∃ F W T s2 : ℤ,
      0 < F ∧ -W < T ∧ T < W ∧
      F ^ 2 % 8 = 1 ∧ W % 8 ≠ 1 ∧
      (s2 = 1 ∨ s2 = -1) ∧ F ^ 2 ∣ W + 2 * s2 * T ∧ ¬ (F ^ 2 < W)) ∧
    -- (3) Omitiendo T < W (F = 3, W = 9, T = 9, s2 = 1): F^2 = W
    (∃ F W T s2 : ℤ,
      0 < F ∧ -W < T ∧ ¬ (T < W) ∧
      F ^ 2 % 8 = 1 ∧ W % 8 = 1 ∧ T % 8 = 1 ∧
      (s2 = 1 ∨ s2 = -1) ∧ F ^ 2 ∣ W + 2 * s2 * T ∧ ¬ (F ^ 2 < W)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨3, 9, 0, 1, by omega, by omega, by omega, by omega, by omega, by omega,
           Or.inl rfl, ⟨1, by ring⟩, by omega⟩
  · exact ⟨3, 5, 2, 1, by omega, by omega, by omega, by omega, by omega,
           Or.inl rfl, ⟨1, by ring⟩, by omega⟩
  · exact ⟨3, 9, 9, 1, by omega, by omega, by omega, by omega, by omega, by omega,
           Or.inl rfl, ⟨3, by ring⟩, by omega⟩

/-- **Teorema Maestro del Teorema #640**: reúne el extracto puro y los cuatro motores. -/
theorem teorema_640_maestro_cota_F2_menor_W :
    (∀ F W T s2 : ℤ,
      0 < F → -W < T → T < W →
      F ^ 2 % 8 = 1 → W % 8 = 1 → T % 8 = 1 →
      (s2 = 1 ∨ s2 = -1) → F ^ 2 ∣ W + 2 * s2 * T →
      F ^ 2 < W ∧ F ^ 2 + 8 ≤ W) ∧
    (∀ F : ℤ, F ^ 2 % 8 = 1 ↔ F % 2 = 1) ∧
    (∀ F : ℤ, 3 ≤ F → F % 2 = 1 →
      F ^ 2 ∣ (F ^ 2 + 16) + 2 * 1 * (F ^ 2 - 8) ∧
      F ^ 2 ∣ (F ^ 2 + 16) + 2 * (-1) * (F ^ 2 + 8)) := by
  refine ⟨?_, motor2_salto_discreto_mod8_y_paridad_F_640.1, ?_⟩
  · intro F W T s2 hF hTlow hThigh hFmod hWmod hTmod hs2 hdiv
    exact ⟨cota_F2_menor_W_posI_mm_c1 F W T s2 hF hTlow hThigh hFmod hWmod hTmod hs2 hdiv,
           (motor2_salto_discreto_mod8_y_paridad_F_640.2 F W T s2 hF hTlow hThigh hFmod hWmod hTmod hs2 hdiv).1⟩
  · intro F hF3 hFodd
    have h := motor3_optimalidad_familias_infinitas_640 F hF3 hFodd
    exact ⟨h.1.2.2.2.2.2.2, h.2.2.2.2.2.2.2⟩

end CuadradosMagicos3x3.Nivel3

#print axioms CuadradosMagicos3x3.Nivel3.cota_F2_menor_W_posI_mm_c1
#print axioms CuadradosMagicos3x3.Nivel3.motor1_cotas_refinadas_cuatro_cuadrantes_640
#print axioms CuadradosMagicos3x3.Nivel3.motor2_salto_discreto_mod8_y_paridad_F_640
#print axioms CuadradosMagicos3x3.Nivel3.motor3_optimalidad_familias_infinitas_640
#print axioms CuadradosMagicos3x3.Nivel3.motor4_necesidad_hipotesis_contraejemplos_640
#print axioms CuadradosMagicos3x3.Nivel3.teorema_640_maestro_cota_F2_menor_W
