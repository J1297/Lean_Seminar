# Mögliche Prof-Fragen: Vortrag 1 „Programmverifikation mit Lean 4“

Nur die Fragen. Antworten und Lücken-Überblick: `Prof-Fragen_Antworten.md` (gleiche Nummern).

Priorität: ★★★ = sehr wahrscheinlich · ★★ = gut möglich · ★ = Vertiefung. In Klammern: betroffene Folie (F) bzw. Lernziel/Auftrag.

## A. Vertrauen und Kernel: „Wann ist ein Beweis wirklich korrekt?“

1. ★★★ Was genau prüft der Kernel, und warum soll ich ihm vertrauen? (F3)
2. ★★★ Was gehört alles zur „Trusted Computing Base“? Reicht der Kernel? (F3, F2)
3. ★★★ Wie stellst du sicher, dass kein `sorry` oder selbst gemachtes Axiom im Beweis steckt? (F3, Abgabe)
4. ★★ Wird `#eval` auch vom Kernel geprüft? (F5, F11, F12)
5. ★★ Was ist der „Calculus of Inductive Constructions“ genau, und ist Lean exakt CIC? (F3)
6. ★ Ist Leans Logik konsistent? Woher weiß man das? (F3)

## B. Programmverifikation: Spezifikation, Modell, Grenzen

7. ★★★ Wer garantiert, dass die Spezifikation stimmt? (F2, F11, Backup F17)
8. ★★★ Bei `pfandZurueck`: Warum nicht einfach `n * 25` implementieren? Was bringt der Beweis dann? (F11)
9. ★★ Folie 4 sagt, „summe = summe + 25“ sei als Gleichung falsch. Kann man imperative Programme nicht verifizieren? (F4)
10. ★★ Beweist du damit, dass die Python-Kasse oder die echte Software korrekt ist? (F2, F4)
11. ★★ `Nat` ist unbeschränkt. Echte Kassen rechnen mit 64-Bit-Zahlen. Was ist mit Überlauf? (F5, F11)
12. ★★ Folie 2: „für jeden Artikel, **jederzeit**“: Wie würde man „jederzeit“ formalisieren? (F2)

## C. Funktionale Programmierung und Typen

13. ★★★ „Jeder Ausdruck hat genau einen Typ“ (F14): Stimmt das? Was ist mit `119`?
14. ★★ Lean hat doch `let mut`, `for`-Schleifen und `IO`. Wie passt das zu „keine Seiteneffekte“? (F4)
15. ★★★ Warum muss Lean prüfen, dass die Rekursion terminiert? (F6)
16. ★★ `mitPfand g - preis g = 25` (F8): Was macht `-` auf `Nat`, z. B. `3 - 5`?
17. ★★ Rechnet Lean wirklich mit `succ (succ (succ zero))`? Ist das nicht furchtbar langsam? (F6)
18. ★ Warum ist in den Mustern `n + 1` erlaubt, obwohl der Konstruktor `Nat.succ n` ist? (F4 vs. F6)

## D. Logik und Curry–Howard

19. ★★★ Was ist die Curry–Howard-Korrespondenz? Erkläre sie an einem Beispiel. (Lernziel; nur F14; Backup F22)
20. ★★★ Zeig mir den Termbeweis zu Folie 10. Wie entsteht er aus den Taktiken? (F10; Backup F19)
21. ★★ Warum gibt es `Prop` getrennt von `Type`? (F14, Backup F22)
22. ★★★ Folie 9: Wie unterscheidet Lean einen falschen Satz von einem noch nicht fertigen Beweis?
23. ★★ Ist jede wahre Aussage beweisbar? (F9)
24. ★★ Ist Lean konstruktiv oder klassisch? Gilt `P ∨ ¬P`? (F10)
25. ★ Was macht `constructor` bei `P ∨ Q`? (F10)
26. ★ Was bedeutet `⊢`? (F9, F10)

## E. Taktiken, Gleichheit, Automatisierung

27. ★★★ Was macht `rfl` genau? Folie 8 sagt „ausrechnen“. (F8, F11)
28. ★★★ Unterschied definitorische vs. propositionale Gleichheit? (F8, F11, F12)
29. ★★ Was macht `rw [h]` intern, und warum ist das Ziel danach von selbst zu? (F8, F11)
30. ★★ Woher kommen `Nat.succ_mul`, `Nat.succ_add`, `Nat.add_succ`, und warum braucht man sie? (F11, Demo; Auftrag 4)
31. ★★ Warum nicht einfach `simp` oder `omega`? (F11, Demo; Auftrag 5)
32. ★ Wie funktioniert `decide`? (F9)

## F. Induktion

33. ★★★ Woher kommt das Induktionsprinzip in Lean? Ist das ein Axiom? (F11, Demo)
34. ★★ Was ist, wenn die Induktion „nicht durchgeht“? Beispiel Kasse mit Zwischensumme. (Backup F21)
35. ★★ Ist die Induktionsannahme nicht zirkulär? Man nimmt doch an, was man zeigen will. (F11)
36. ★ Warum Induktion über `n` und nicht über etwas anderes? Bei `0 + n = n`? (F11, Backup F25)

## G. Live-Demo und Werkzeug

37. ★★ Der Beweis scheitert nach dem Fehler: Heißt das, das Programm ist falsch? (F12)
38. ★ Was zeigt der Infoview genau, und woher weiß er das? (F10, F12)
39. ★ Warum Lean und nicht Coq/Rocq, Isabelle oder Dafny?
40. ★ Welche Teile hast du selbst erarbeitet, welche mit KI? (F13; Abgabe)

## H. Einstieg und Abgrenzung

41. ★★★ Du startest mit KI-generierten Mathe-Beweisen. Wie unterscheiden sich mathematische Beweise von Programmbeweisen in Lean? (Einstieg, F2, F10, F11)
