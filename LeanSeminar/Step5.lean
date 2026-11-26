/-!
# Arbeitsauftrag 5: `rw` und `simp`

Gleichheitsziel: „Milch mit Pfand kostet dasselbe, egal ob man `preis + 0` oder `preis`
schreibt und in welcher Reihenfolge man addiert.“
-/

namespace Umformen

def mitPfand (preis : Nat) : Nat :=
  preis + 25

/-!
## `rw`: jeden Schritt selbst angeben

`rw [h]` ersetzt im Ziel die linke Seite von `h` durch die rechte. Ist das Ziel danach
von der Form `a = a`, schließt `rw` es automatisch.
-/

theorem pfand_rw (preis : Nat) : mitPfand (preis + 0) = 25 + preis := by
  -- ⊢ mitPfand (preis + 0) = 25 + preis
  rw [mitPfand]
  -- ⊢ preis + 0 + 25 = 25 + preis
  rw [Nat.add_zero]
  -- ⊢ preis + 25 = 25 + preis
  rw [Nat.add_comm]

/-!
## `simp`: Lean sucht die Umformungen selbst

`simp` wendet eine große Sammlung von Vereinfachungsregeln an, etwa `x + 0 = x`, bis
sich nichts mehr ändert. In eckigen Klammern gibt man zusätzliche Regeln mit.

`simp [mitPfand]` allein faltet die Definition auf und streicht `+ 0`, bleibt aber bei
`preis + 25 = 25 + preis` stehen. Die Kommutativität muss man ausdrücklich erlauben.
-/

theorem pfand_simp (preis : Nat) : mitPfand (preis + 0) = 25 + preis := by
  simp [mitPfand, Nat.add_comm]

/-!
## Unvollständiger Beweis (nur für die Live-Demo)

Zum Ausprobieren einkommentieren: Nach den ersten beiden Umformungen ist das Ziel noch
nicht geschlossen. Lean meldet `unsolved goals`, und der Infoview zeigt die verbleibende
Aufgabe:

    preis : Nat
    ⊢ preis + 25 = 25 + preis

```
theorem pfand_offen (preis : Nat) : mitPfand (preis + 0) = 25 + preis := by
  rw [mitPfand, Nat.add_zero]
```
-/

end Umformen
