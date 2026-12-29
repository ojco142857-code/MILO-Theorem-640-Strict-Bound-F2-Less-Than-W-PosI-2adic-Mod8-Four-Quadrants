# Teorema #640 de MILO (`cota_F2_menor_W_posI_mm_c1`)

**Autor / Author:** Guillermo Antonio Rojas Avilés — MILO, Honda, Tolima, Colombia ([cuadradosmagicos3x3.com](https://cuadradosmagicos3x3.com/))  
**Fuente en MILO / Source in MILO:** `FORMAL_N3/AuditoriaSeccion8_17.lean`, Sección 8.17, líneas 435–477  
**Verificación formal / Formal verification:** Lean 4.36.0 (`leanprover/lean4:v4.36.0`) + Mathlib (`0 sorry`, `0 sorryAx`, sin `native_decide`, únicamente axiomas estándar)

---

## Español

### Enunciado del Teorema #640

Sean $F, W, T, s_2 \in \mathbb{Z}$ tales que:
1. $0 < F$ y $-W < T < W$,
2. $F^2 \bmod 8 = 1$, $W \bmod 8 = 1$ y $T \bmod 8 = 1$,
3. $s_2 = 1$ o $s_2 = -1$,
4. $F^2 \mid (W + 2 s_2 T)$.

Entonces $F^2 < W$.

### Motores estructurales verificados (`Teorema640CotaF2MenorWPosIVerificado.lean`)

1. **`motor1_cotas_refinadas_cuatro_cuadrantes_640`**: desglose exacto por $(s_2, \operatorname{sgn} q)$ en $W + 2 s_2 T = F^2 q$, demostrando $q \ge 3 \land F^2 < W$ ($s_2 = 1, q > 0$), $q \le -5 \land 5 F^2 < W$ ($s_2 = 1, q \le 0$), $q \ge 7 \land 7 F^2 < 3 W$ ($s_2 = -1, q > 0$) y $q \le -1 \land F^2 < W$ ($s_2 = -1, q \le 0$).
2. **`motor2_salto_discreto_mod8_y_paridad_F_640`**: equivalencia $F^2 \bmod 8 = 1 \iff F \bmod 2 = 1$ y mejora discreta $F^2 + 8 \le W$ con $8 \mid (W - F^2)$.
3. **`motor3_optimalidad_familias_infinitas_640`**: familias infinitas explícitas para todo impar $F \ge 3$ con $W = F^2 + 16$ en ambas ramas ($T_+ = F^2 - 8, q = 3$ y $T_- = F^2 + 8, q = -1$), probando que la constante $1$ en $F^2 < W$ es asintóticamente óptima ($W / F^2 \to 1$).
4. **`motor4_necesidad_hipotesis_contraejemplos_640`**: tres contraejemplos enteros explícitos (`(3, 9, 0, 1)`, `(3, 5, 2, 1)` y `(3, 9, 9, 1)`) que prueban la necesidad estricta de $T \equiv 1 \pmod 8$, $W \equiv 1 \pmod 8$ y $T < W$.
5. **`teorema_640_maestro_cota_F2_menor_W`**: conjunción maestra del Teorema `#640` y sus motores.

### Alcance honesto

El paquete cierra incondicionalmente el régimen $F^2 \ge W$ (y $F^2 + 8 > W$) en Posición I $(-1, -1)$ de la rama $c = 1$ bajo las hipótesis enunciadas. No cierra por sí solo el régimen $F^2 + 8 \le W$, el nivel $N_3$ global ni el problema general $9/9$ con $\omega(E) \ge 4$.

---

## English

### Statement of Theorem #640

Let $F, W, T, s_2 \in \mathbb{Z}$ satisfy $0 < F$, $-W < T < W$, $F^2 \equiv W \equiv T \equiv 1 \pmod 8$, $s_2 \in \{1, -1\}$, and $F^2 \mid (W + 2 s_2 T)$. Then $F^2 < W$ (and in fact $F^2 + 8 \le W$).

### Package contents (12 files)

| File | Description |
| :--- | :--- |
| `Articulo_Cientifico_Teorema_640.pdf` / `.tex` | Scientific paper (A4, 2.5 cm margins, continuous flow) |
| `Demostracion_Completa_Teorema_640.pdf` / `.tex` | Full step-by-step proof with optimal families and counterexamples |
| `Teorema640CotaF2MenorWPosI.lean` | Pure Lean 4 extract of Theorem `#640` |
| `Teorema640CotaF2MenorWPosIVerificado.lean` | Four structural engines + Master Theorem + `#print axioms` |
| `VERIFICACION_FINAL_LEAN.txt` | Formal verification summary |
| `verificacion_lean_registro.txt` | Raw Lean 4.36.0 compilation and `#print axioms` log |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Lake configuration (`leanprover/lean4:v4.36.0`) |
| `README.md` | Bilingual scientific documentation (ES/EN) |
