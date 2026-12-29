import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CuadradosMagicos3x3.Nivel3

/-!
# Teorema #640 de MILO (`cota_F2_menor_W_posI_mm_c1`)

Extracto puro del Teorema `#640` del Índice Maestro de MILO, procedente de
`FORMAL_N3/AuditoriaSeccion8_17.lean` (Sección 8.17, líneas 435–477).

Cota incondicional `F^2 < W` en Posición I `(-1, -1)` de la rama `c = 1` de `N3`
para el caso `p ≡ 1 (mod 3)` con `F^2 ∣ (W + 2 * s2 * T)`, `F > 0`, `-W < T < W`,
`F^2 % 8 = 1`, `W % 8 = 1`, `T % 8 = 1` y `s2 ∈ {1, -1}`.
-/

theorem cota_F2_menor_W_posI_mm_c1
    (F W T s2 : ℤ)
    (hF : 0 < F)
    (hTlow : -W < T) (hThigh : T < W)
    (hFmod : F ^ 2 % 8 = 1) (hWmod : W % 8 = 1) (hTmod : T % 8 = 1)
    (hs2 : s2 = 1 ∨ s2 = -1)
    (hdiv : F ^ 2 ∣ W + 2 * s2 * T) :
    F ^ 2 < W := by
  rcases hdiv with ⟨q, hq⟩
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
      linarith only [h3F2, hq, hThigh]
    · have hqneg : q ≤ -1 := by omega
      have hle : F ^ 2 * q ≤ -F ^ 2 := by
        have := mul_le_mul_of_nonneg_left hqneg (le_of_lt hF2_pos)
        linarith only [this]
      linarith only [hle, hq, hTlow]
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
      linarith only [h7F2, hq, hTlow, hF2_pos]
    · have hqneg : q ≤ -1 := by omega
      have hle : F ^ 2 * q ≤ -F ^ 2 := by
        have := mul_le_mul_of_nonneg_left hqneg (le_of_lt hF2_pos)
        linarith only [this]
      linarith only [hle, hq, hThigh]

end CuadradosMagicos3x3.Nivel3

#print axioms CuadradosMagicos3x3.Nivel3.cota_F2_menor_W_posI_mm_c1
