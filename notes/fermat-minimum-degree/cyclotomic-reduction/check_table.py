"""Verify the exceptional character indices in the Hart–Harvey–Ong table."""

import argparse
import hashlib
import tarfile


def check(path):
    checksum = hashlib.md5()
    count = 0
    exceptions = {3: [], 5: []}
    seventh = {}
    with tarfile.open(path, "r|bz2") as archive:
        for member in archive:
            if member.name != "twobillion/indices.txt":
                continue
            data = archive.extractfile(member)
            tail = b""
            for block in iter(lambda: data.read(2**20), b""):
                checksum.update(block)
                lines = (tail + block).split(b"\n")
                tail = lines.pop()
                count += len(lines)
                for line in lines:
                    if b" " not in line:
                        continue
                    prime, *indices = map(int, line.split())
                    for gap in (3, 5):
                        if prime - gap in indices:
                            exceptions[gap].append(prime)
                            seventh[prime] = prime - 7 in indices
            if tail:
                raise ValueError("Incomplete final record")
            break

    expected = {3: [16843, 2124679], 5: [37, 325669433]}
    if checksum.hexdigest() != "1058f8add5f70c71d578c7cd87e00a7e":
        raise ValueError("The uncompressed table differs from the authors' checksum")
    if count != 105097564 or exceptions != expected or any(seventh.values()):
        raise ValueError((count, exceptions, seventh))
    print(f"Checked {count:,} odd-prime records and the authors' MD5.")
    print(exceptions)
    print("The seventh character is available at all four exceptional primes.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("table", help="Path to the authors' twobillion.tar.bz2")
    check(parser.parse_args().table)
