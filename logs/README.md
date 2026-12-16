# Search logs

The number in each filename is the side length of the board. See [reproduction instructions](../REPRODUCING.md) for the commands and resource requirements.

| Files | Meaning |
| --- | --- |
| [run13.txt](run13.txt) and other run files | Exact row and column profile searches, including disconnected tiles |
| [audit13.txt](audit13.txt) and other audit files | Candidate pairs from the second implementation, before removing signature collisions |
| [resolutions.txt](resolutions.txt) | Exact checks of every reciprocal candidate from the audit |
| [seven.txt](seven.txt) and [moments.txt](moments.txt) | Two ways to eliminate the extra profile pair at side 7 |
| [con17.txt](con17.txt), [con19.txt](con19.txt) and other con files | Edge-connected shapes only. [Side 9](con9.txt) is a composite control. |
